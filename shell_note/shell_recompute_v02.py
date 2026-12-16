import numpy as np, math, time, json, sys
T0 = time.time()
NMAX = 630_957_344            # = floor(10^8.8) = A1 at X = 10^16
SEG  = 1 << 22
FULL = 10_000_000             # every N up to here is kept, for exact sums
# constants computed 14 Dec 2026 (400 zeros; second value includes a conjectural tail)
KAPPA_PART, KAPPA = 0.028697, 0.028982
D_PART, D_CONST   = 0.116997, 0.117961
BETA = 0.029052
C_INT = 2*KAPPA/3
R = 9/11

def floor_pow10(num, den):
    """floor(10^(num/den)), exact integer arithmetic"""
    target = 10**num
    lo, hi = 1, 10**(num//den + 1)
    while lo < hi:
        mid = (lo + hi + 1)//2
        if mid**den <= target: lo = mid
        else: hi = mid - 1
    return lo

# ---- windows -----------------------------------------------------------------
rwin = []                                   # X = 10^(j/2): (logX10, A0, A1) with A0=floor(X^.45), A1=floor(X^.55)
for j in range(10, 33):
    rwin.append((j/2, floor_pow10(9*j, 40), floor_pow10(11*j, 40)))
assert rwin[-1][2] == NMAX, rwin[-1]
spec = set(a1 for (k, a0, a1) in rwin if float(k).is_integer())
spec |= {10**k for k in range(3, 9)} | {6_479_594, NMAX} | {2**k for k in range(10, 30)}
spec = np.array(sorted(spec), dtype=np.int64)
Ns = np.floor(np.exp(np.linspace(math.log(1000.0), math.log(float(NMAX)), 8001))).astype(np.int64)
Ns[-1] = NMAX
Nall = np.unique(np.concatenate([Ns, spec]))
Nall = Nall[(Nall >= 1000) & (Nall <= NMAX)]
A0g = np.floor(Nall.astype(np.float64)**R).astype(np.int64)      # r-window lower ends on the grid

need = set()
for N in Nall.tolist() + spec.tolist(): need.update((N//2, N-1, N))
for a0 in A0g.tolist(): need.add(a0)
def iroot_pow(a1, num=9, den=11):
    """largest a with a^den <= a1^num, exact"""
    t = a1**num; lo, hi = 1, a1
    while lo < hi:
        mid = (lo + hi + 1)//2
        if mid**den <= t: lo = mid
        else: hi = mid - 1
    return lo
rA0exact = {k: iroot_pow(a1) for (k, a0, a1) in rwin}
for (k, a0, a1) in rwin: need.update((a0, a1-1, a1, rA0exact[k]))
for k in range(1, 9): need.update((10**k - 1, 10**k))
need.discard(0)
need = np.array(sorted(need), dtype=np.int64)
rB = np.zeros(len(need)); rP1 = np.zeros(len(need)); rP2 = np.zeros(len(need)); rPM = np.zeros(len(need))
rM = np.zeros(len(need), dtype=np.int64)

# ---- primes to sqrt(NMAX) ------------------------------------------------------
PL = math.isqrt(NMAX)
sv = np.ones(PL+1, dtype=bool); sv[:2] = False
for i in range(2, math.isqrt(PL)+1):
    if sv[i]: sv[i*i::i] = False
primes = np.nonzero(sv)[0].tolist()
logp = [np.float32(math.log(p)) for p in primes]

Bfull = np.zeros(FULL+1); P1full = np.zeros(FULL+1); P2full = np.zeros(FULL+1)
Bc = P1c = P2c = PMc = 0.0; Mc = 0
lo = 1; nseg = 0; t_sieve = t_float = 0.0
WM_DEC = [(10**4, 10**5), (10**5, 10**6), (10**6, 10**7), (10**7, 10**8), (10**8, NMAX)]
wm = [[math.inf, 0, -math.inf, 0] for _ in WM_DEC]   # min, argmin X, max, argmax X of Phi(X) - beta log X at every integer X
while lo <= NMAX:
    hi = min(lo + SEG, NMAX + 1); L = hi - lo
    ta = time.time()
    cnt = np.zeros(L, dtype=np.int8); ls = np.zeros(L, dtype=np.float32); sqf = np.ones(L, dtype=bool)
    for p, lp in zip(primes, logp):
        s = (-lo) % p
        cnt[s::p] += 1
        ls[s::p] += lp
        pp = p*p
        if pp < hi:
            sqf[(-lo) % pp::pp] = False
    tb = time.time(); t_sieve += tb - ta
    n = np.arange(lo, hi, dtype=np.float64)
    lg = np.log(n)
    odd = ((cnt + ((lg - ls) > 1.0).astype(np.int8)) & 1).astype(np.int8)   # one prime factor above sqrt(NMAX) if logs fall short
    mu = np.where(sqf, 1 - 2*odd, 0).astype(np.int8)
    B = np.cumsum(mu*lg*np.sqrt(n)) + Bc
    w = (2*n + 1)/(n*n*(n+1)*(n+1))
    Bw = B*w
    P1 = np.cumsum(Bw) + P1c
    P2 = np.cumsum(B*Bw) + P2c
    M = np.cumsum(mu, dtype=np.int64) + Mc
    Mf = M.astype(np.float64)
    PM = np.cumsum(Mf*Mf/(n*(n+1))) + PMc
    Xs = n + 1.0                                  # Phi(X) = PM[X-1] at integer X
    F = PM - BETA*np.log(Xs)
    for di, (xa, xb) in enumerate(WM_DEC):
        a = max(lo, xa - 1); b = min(hi, xb)        # n in [a, b) gives X = n+1 in [xa, xb]
        if a < b:
            seg = F[a-lo:b-lo]; j = int(np.argmin(seg)); J = int(np.argmax(seg))
            if seg[j] < wm[di][0]: wm[di][0], wm[di][1] = float(seg[j]), a + j + 1
            if seg[J] > wm[di][2]: wm[di][2], wm[di][3] = float(seg[J]), a + J + 1
    i0, i1 = np.searchsorted(need, lo), np.searchsorted(need, hi)
    if i1 > i0:
        ix = need[i0:i1] - lo
        rB[i0:i1] = B[ix]; rP1[i0:i1] = P1[ix]; rP2[i0:i1] = P2[ix]; rM[i0:i1] = M[ix]; rPM[i0:i1] = PM[ix]
    if lo <= FULL:
        m = min(hi, FULL + 1)
        Bfull[lo:m] = B[:m-lo]; P1full[lo:m] = P1[:m-lo]; P2full[lo:m] = P2[:m-lo]
    Bc, P1c, P2c, PMc, Mc = float(B[-1]), float(P1[-1]), float(P2[-1]), float(PM[-1]), int(M[-1])
    t_float += time.time() - tb
    lo = hi; nseg += 1
T1 = time.time()

# ---- window formula from prefix values ----------------------------------------
def at(arr, a):
    a = np.asarray(a, dtype=np.int64)
    i = np.searchsorted(need, a)
    ok = (a > 0)
    i = np.where(ok, np.minimum(i, len(need)-1), 0)
    assert np.all(need[i][ok] == a[ok]), "index not recorded"
    return np.where(ok, arr[i], 0)
def Qwin(a0, a1):
    a0 = np.asarray(a0, dtype=np.int64); a1 = np.asarray(a1, dtype=np.int64)
    B0, B1 = at(rB, a0), at(rB, a1)
    f0, f1 = a0.astype(np.float64), a1.astype(np.float64)
    bdy = (B1 - B0)**2/f1**2
    inter = (at(rP2, a1-1) - at(rP2, a0)) - 2*B0*(at(rP1, a1-1) - at(rP1, a0)) + B0**2*(1/(f0+1)**2 - 1/f1**2)
    return bdy + inter, bdy, inter
def Qdirect(a0, a1):                       # straight from the definition, needs a1 <= FULL
    S = Bfull[a0+1:a1] - Bfull[a0]
    a = np.arange(a0+1, a1, dtype=np.float64)
    inter = float(np.sum(S*S*(2*a+1)/(a*a*(a+1)*(a+1))))
    bdy = float((Bfull[a1]-Bfull[a0])**2/a1**2)
    return bdy + inter, bdy, inter
def pred(V, r=R):                          # leading term (theorem under (H)) and with heuristic second-order term
    lead = KAPPA*(2/3)*(1 - r**3)*V**3
    return lead, lead + KAPPA*(1 + r*r)*V**2

P = []
def pr(s=""): P.append(s)
pr("=== SHELL QUADRATIC FORM: EXACT RECOMPUTATION, v02 of 16 Dec 2026 (v01 of 15 Dec plus [2b] and [7b]) ===")
pr(f"numpy {np.__version__}; float64 throughout; Moebius by segmented sieve; NMAX = {NMAX:,} ({nseg} segments of {SEG:,})")
pr(f"time: sieve {t_sieve:.1f} s, running sums {t_float:.1f} s, total loop {T1-T0:.1f} s")
pr("")
pr("[1] CHECKS")
known = {1:-1, 2:1, 3:2, 4:-23, 5:-48, 6:212, 7:1037, 8:1928}
okM = True
for k in range(1, 9):
    v = int(at(rM, 10**k)); okM &= (v == known[k])
    pr(f"  M(10^{k}) = {v:>6d}   known {known[k]:>6d}   {'ok' if v == known[k] else 'MISMATCH'}")
pr(f"  M(NMAX) = {Mc},  M/sqrt = {Mc/math.sqrt(NMAX):+.4f}")
for N, ref in ((10**7, 86.5777400), (6_479_594, 119.2895171)):
    q, b, i = Qwin(N//2, N); qd = Qdirect(N//2, N)[0]
    pr(f"  Q_d({N:,}) prefix formula {float(q):.7f}   direct sum {qd:.7f}   13 Dec report {ref:.7f}   diff {float(q)-ref:+.2e}")
pr("")
pr("[2] MARCH WINDOW (A0, A1] = (floor(X^0.45), floor(X^0.55)], i.e. A0 = A1^(9/11)")
pr("    published = Zenodo preprint (X = 1e5..1e9); later = author's later runs (X = 1e10..1e16)")
pub = {5:(4.07,2.29), 6:(3.11,4.37), 7:(4.90,12.53), 8:(0.02,10.37), 9:(0.19,12.87)}
later = {10:35.25, 11:25.49, 12:31.83, 13:54.54, 14:58.98, 15:81.11, 16:83.63}
pr(f"  {'log10X':>6} {'A0':>11} {'A1':>12} {'V=logA1':>8} {'boundary':>9} {'interior':>9} {'Q':>9} {'earlier':>9} {'diff':>7} {'lead':>7} {'lead+2nd':>8} {'Q/pred':>6} {'Q/logA1':>7} {'Q/V^2':>6} {'M/sqrtA1':>8}")
rw_rows = []
for (k, a0, a1) in rwin:
    q, b, i = (float(x) for x in Qwin(a0, a1)); V = math.log(a1); ld, full = pred(V)
    if float(k).is_integer() and int(k) in pub: e = sum(pub[int(k)])
    elif float(k).is_integer() and int(k) in later: e = later[int(k)]
    else: e = None
    es = f"{e:9.2f} {q-e:+7.2f}" if e is not None else f"{'':>9} {'':>7}"
    pr(f"  {k:6.1f} {a0:>11,d} {a1:>12,d} {V:8.3f} {b:9.3f} {i:9.3f} {q:9.3f} {es} {ld:7.2f} {full:8.2f} {q/full:6.2f} {q/V:7.2f} {q/V**2:6.3f} {int(at(rM,a1))/math.sqrt(a1):+8.3f}")
    rw_rows.append(dict(log10X=k, A0=a0, A1=a1, V=V, boundary=b, interior=i, Q=q, earlier=e, lead=ld, pred=full, M_over_sqrt=int(at(rM,a1))/math.sqrt(a1)))
for k in (5, 6, 7, 8, 9):
    a0, a1 = [(x[1], x[2]) for x in rwin if x[0] == k][0]
    qd = Qdirect(a0, a1); q = float(Qwin(a0, a1)[0])
    pr(f"  direct-sum check X=1e{k}: {qd[0]:.6f} (bdy {qd[1]:.4f}, int {qd[2]:.4f})  prefix {q:.6f}  published bdy/int {pub[k][0]:.2f}/{pub[k][1]:.2f}")
ik = [r for r in rw_rows if float(r['log10X']).is_integer()]
rat = np.array([r['Q']/r['pred'] for r in ik]); ratl = np.array([r['Q']/r['lead'] for r in ik])
pr(f"  12 integer-X rows: Q/(lead+2nd) mean {rat.mean():.3f}, min {rat.min():.2f}, max {rat.max():.2f}; last six mean {rat[-6:].mean():.3f};  Q/lead mean {ratl.mean():.3f}, last six {ratl[-6:].mean():.3f}")
pr("")
pr("[3] MARCH WINDOW ON A LOG GRID OF A1 (8001 points, 1e3..NMAX): Q(floor(A1^(9/11)), A1) against the prediction")
qg, bg, ig = Qwin(A0g, Nall); Vg = np.log(Nall.astype(np.float64)); ldg, fullg = pred(Vg)
pr(f"  {'A1 range':>16} {'pts':>5} {'mean Q/(lead+2nd)':>18} {'median':>7} {'min':>6} {'max':>6} {'mean Q/lead':>12} {'mean bdy/Q':>10} {'mean Q/V^3':>10}")
edges = [1e3, 1e4, 1e5, 1e6, 1e7, 1e8, NMAX+1]
g3 = []
for e0, e1 in zip(edges[:-1], edges[1:]):
    m = (Nall >= e0) & (Nall < e1); x = qg[m]/fullg[m]
    pr(f"  {e0:8.0e}-{e1:7.1e} {m.sum():5d} {x.mean():18.3f} {np.median(x):7.3f} {x.min():6.2f} {x.max():6.2f} {(qg[m]/ldg[m]).mean():12.3f} {(bg[m]/qg[m]).mean():10.3f} {(qg[m]/Vg[m]**3).mean():10.5f}")
    g3.append(dict(lo=e0, hi=e1, n=int(m.sum()), mean=float(x.mean()), median=float(np.median(x)), min=float(x.min()), max=float(x.max()), mean_over_lead=float((qg[m]/ldg[m]).mean())))
x = qg/fullg
pr(f"  whole grid: mean Q/(lead+2nd) {x.mean():.3f}; A1 >= 1e6: {x[Nall>=1e6].mean():.3f}; leading constant kappa*(2/3)(1-r^3) = {KAPPA*(2/3)*(1-R**3):.5f}; kappa*(1+r^2) = {KAPPA*(1+R*R):.5f}")
pr("")
pr("[4] DYADIC WINDOW Q_d(N) = Q(floor(N/2), N)  (the conjecture as stated) AND PREFIX ENERGY I(N) = Q(0,N) - boundary")
pr(f"  {'N':>13} {'V=logN':>7} {'Q_d':>9} {'boundary':>9} {'interior':>9} {'Q_d/V^2':>8} {'Q_d/V^3':>8} {'M/sqrtN':>8} {'I(N)/V^3':>9} {'Q_p/V^3':>8}")
dy_rows = []
qs, bs, is_ = Qwin(spec//2, spec)
for N, q, b, i in zip(spec.tolist(), qs, bs, is_):
    V = math.log(N); I = float(at(rP2, N-1)); Bn = float(at(rB, N)); qp = I + Bn*Bn/N**2
    pr(f"  {N:>13,d} {V:7.3f} {q:9.3f} {b:9.3f} {i:9.3f} {q/V**2:8.4f} {q/V**3:8.5f} {int(at(rM,N))/math.sqrt(N):+8.3f} {I/V**3:9.5f} {qp/V**3:8.5f}")
    dy_rows.append(dict(N=N, V=V, Qd=float(q), boundary=float(b), interior=float(i), M_over_sqrt=int(at(rM,N))/math.sqrt(N), I_over_V3=I/V**3, Qp_over_V3=qp/V**3))
pr(f"  constants: D = {D_CONST} (partial {D_PART}), c = 2kappa/3 = {C_INT:.6f}, kappa = {KAPPA}")
pr("")
pr("[5] DYADIC WINDOW, EVERY N <= 1e7 (exact sums)")
S1 = 0.0; S2 = 0.0; QY = 0.0; rows5 = []; decmax = {}
marks = [10**k for k in range(3, 8)]; s1m = {}; s2m = {}; qym = {}
CH = 2_000_000; n0 = 2
while n0 <= FULL:
    n1 = min(n0 + CH, FULL + 1)
    N = np.arange(n0, n1, dtype=np.int64); a = N//2; f = N.astype(np.float64); fa = a.astype(np.float64)
    B0 = Bfull[a]
    Q = (Bfull[N]-B0)**2/f**2 + (P2full[N-1]-P2full[a]) - 2*B0*(P1full[N-1]-P1full[a]) + B0**2*(1/(fa+1)**2 - 1/f**2)
    V = np.log(f)
    c1 = S1 + np.cumsum(Q/f); c2 = S2 + np.cumsum(Q/(f*V*V)); c3 = QY + np.cumsum(Q*np.log1p(1/f))
    for mk in marks:
        if n0 <= mk < n1: s1m[mk] = float(c1[mk-n0]); s2m[mk] = float(c2[mk-n0]); qym[mk] = float(c3[mk-n0])
    S1, S2, QY = float(c1[-1]), float(c2[-1]), float(c3[-1])
    r2 = Q/(V*V)
    for d in range(1, 7):
        m = (N >= 10**d) & (N < 10**(d+1))
        if m.any():
            j = int(np.argmax(np.where(m, r2, -1.0))); cur = decmax.get(d, (0.0, 0, 0.0))
            if r2[j] > cur[0]: decmax[d] = (float(r2[j]), int(N[j]), float(Q[j]))
    n0 = n1
audit = {10**3:(0.03626,0.17884), 10**4:(0.03672,0.16170), 10**5:(0.03716,0.15166), 10**6:(0.03706,0.14474), 10**7:(0.03687,0.13971)}
pr(f"  {'X':>9} {'sum Q_d/N / log^3 X':>20} {'14 Dec':>8} {'(1/logX) sum Q_d/(N log^2 N)':>30} {'14 Dec':>8} {'Qcal(Y)/Y^3':>12}")
for mk in marks:
    lx = math.log(mk); Y = math.log((mk+1)/2)
    pr(f"  {mk:>9,d} {s1m[mk]/lx**3:20.5f} {audit[mk][0]:8.5f} {s2m[mk]/lx:30.5f} {audit[mk][1]:8.5f} {qym[mk]/Y**3:12.5f}")
pr("  largest Q_d(N)/log^2 N in each decade (every N):")
for d in sorted(decmax): pr(f"    10^{d}..10^{d+1}: max {decmax[d][0]:.4f} at N = {decmax[d][1]:,}  (Q_d = {decmax[d][2]:.3f})")
pr("")
pr("[6] DYADIC WINDOW ON THE LOG GRID (1e3..NMAX) AND THE AVERAGES CONTINUED BY QUADRATURE")
qd_, bd_, id_ = Qwin(Nall//2, Nall); y = Vg; r2 = qd_/y**2
pr(f"  {'N range':>16} {'pts':>5} {'mean':>7} {'q05':>7} {'median':>7} {'q95':>7} {'max':>7} {'argmax N':>13} {'max Q_d/V^3':>11} {'mean bdy/Q_d':>12}   (columns 3-7: Q_d/log^2 N)")
g6 = []
for e0, e1 in zip(edges[:-1], edges[1:]):
    m = (Nall >= e0) & (Nall < e1); z = r2[m]; j = int(np.argmax(z))
    pr(f"  {e0:8.0e}-{e1:7.1e} {m.sum():5d} {z.mean():7.4f} {np.quantile(z,0.05):7.4f} {np.median(z):7.4f} {np.quantile(z,0.95):7.4f} {z.max():7.4f} {int(Nall[m][j]):>13,d} {(qd_[m]/y[m]**3).max():11.5f} {(bd_[m]/qd_[m]).mean():12.3f}")
    g6.append(dict(lo=e0, hi=e1, n=int(m.sum()), mean=float(z.mean()), q05=float(np.quantile(z,0.05)), median=float(np.median(z)), q95=float(np.quantile(z,0.95)), max=float(z.max()), argmax=int(Nall[m][j])))
def trap(fv, m):
    yy = y[m]; ff = fv[m]; return float(np.sum(0.5*(ff[1:]+ff[:-1])*np.diff(yy)))
m67 = (Nall >= 10**6) & (Nall <= 10**7)
pr(f"  quadrature test on [1e6,1e7]: grid integral of Q_d dlogN = {trap(qd_, m67):.4f}  exact sum Q_d/N = {s1m[10**7]-s1m[10**6]:.4f};  with 1/log^2: {trap(r2, m67):.5f} vs exact {s2m[10**7]-s2m[10**6]:.5f}")
ext = []
for Xe in (10**8, NMAX):
    m = (Nall >= 10**7) & (Nall <= Xe); lx = math.log(Xe)
    a1v = s1m[10**7] + trap(qd_, m); a2v = s2m[10**7] + trap(r2, m)
    pr(f"  X = {Xe:>11,d}: sum Q_d/N / log^3 X = {a1v/lx**3:.5f}   (1/log X) sum Q_d/(N log^2 N) = {a2v/lx:.5f}   [exact to 1e7, quadrature beyond]")
    ext.append(dict(X=Xe, avg3=a1v/lx**3, logmean=a2v/lx))
pr(f"  limits under (AP): D/3 = {D_CONST/3:.5f} and D = {D_CONST:.5f}")
pr("")
pr("[7] WEAK MERTENS INTEGRAL  Phi = int_1^X M(t)^2/t^2 dt  against beta*log X, beta = 0.029052")
for k in range(3, 9):
    Xv = 10**k; ph = float(at(rPM, Xv-1)); pr(f"  X = 1e{k}: Phi = {ph:.5f}   Phi - beta logX = {ph - BETA*math.log(Xv):.4f}   Phi/logX = {ph/math.log(Xv):.5f}")
ph = PMc; pr(f"  X = NMAX: Phi = {ph:.5f}   Phi - beta logX = {ph - BETA*math.log(NMAX):.4f}   Phi/logX = {ph/math.log(NMAX):.5f}")
pr("")
pr("[7b] WEAK MERTENS AT EVERY INTEGER X: min and max of Phi(X) - beta log X, beta = 0.029052")
for (xa, xb), (mn, amn, mx, amx) in zip(WM_DEC, wm):
    pr(f"  {xa:>11,d} <= X <= {xb:>11,d}: min {mn:.5f} at X = {amn:,d}   max {mx:.5f} at X = {amx:,d}")
pr(f"  overall 1e4 <= X <= NMAX: min {min(w[0] for w in wm):.5f}   max {max(w[2] for w in wm):.5f}")
pr("")
pr("[2b] MARCH WINDOW WITH THE EXACT r-WINDOW LEFT END floor(A1^(9/11)) (Q_r(A1)) AGAINST floor(X^0.45) (Table 1)")
for (k, a0, a1) in rwin:
    if float(k).is_integer():
        ar = rA0exact[k]; qt = float(Qwin(a0, a1)[0]); qr = float(Qwin(ar, a1)[0])
        pr(f"  X = 1e{int(k):>2}: A1 = {a1:>11,d}  floor(X^0.45) = {a0:>9,d}  floor(A1^(9/11)) = {ar:>9,d}  Q(A0,A1) = {qt:.3f}  Q_r(A1) = {qr:.3f}" + ("" if ar == a0 else "   <-- differs"))
pr("")
pr(f"total time {time.time()-T0:.1f} s; Moebius check {'passed' if okM else 'FAILED'}")
txt = "\n".join(P)
open("shell_recompute_v02_output.txt", "w").write(txt + "\n")
json.dump(dict(weak_mertens=[dict(lo=xa, hi=xb, min=w[0], argmin=w[1], max=w[2], argmax=w[3]) for (xa, xb), w in zip(WM_DEC, wm)], rwindow=rw_rows, rgrid=g3, dyadic=dy_rows, dyadic_grid=g6, ext=ext, s1=s1m, s2=s2m), open("shell_recompute_v02.json", "w"), indent=1, default=float)
print(txt)
