"""Figure 1 of the Shell conjecture status note (version 04).

Draws the curve z(t) = D(t)/(1+it) in the complex plane, where
    D(t) = sum over a < k <= b of mu(k) log k / k^(1/2+it),
for the dyadic block a = 5000, b = 10000, and checks formula (1.2) of the note:
    Q(a,b) = (1/pi) * (integral over the real line of |z(t)|^2 dt).

Run:  python3 shell_spiral_v01.py      (needs numpy and matplotlib; about 10 s)
Writes shell_spiral_v01.pdf next to this script and prints the check.
"""
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection

A, B = 5_000, 10_000          # the block a < k <= b
T_INT, DT = 200.0, 0.005      # t-grid for the check of (1.2)
T_PLOT = 40.0                 # range of t drawn
SAVE_KW = dict(metadata={"CreationDate": None})   # no date in the PDF, so reruns give the same file


def mobius(n):
    """mu(0..n) by a sieve."""
    mu = np.ones(n + 1, dtype=np.int64)
    mu[0] = 0
    composite = np.zeros(n + 1, dtype=bool)
    for p in range(2, n + 1):
        if not composite[p]:
            composite[2 * p::p] = True
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
    return mu


def compute(a=A, b=B, t_int=T_INT, dt=DT):
    mu = mobius(b)
    k = np.arange(a + 1, b + 1)
    c = mu[k] * np.log(k) / np.sqrt(k)            # D(t) = sum_k c_k k^(-it)
    w = np.log(k)
    t = np.linspace(0.0, t_int, int(round(t_int / dt)) + 1)
    D = np.empty(t.size, dtype=complex)
    for i in range(0, t.size, 2000):
        D[i:i + 2000] = np.exp(-1j * np.outer(t[i:i + 2000], w)) @ c
    z = D / (1 + 1j * t)

    # Q from the sum (1.1)
    n = np.arange(b + 1)
    Bn = np.cumsum(mu * np.sqrt(n) * np.log(np.maximum(n, 1)))
    S = Bn[a + 1:b + 1] - Bn[a]                    # S_a(n) for n = a+1, ..., b
    m = np.arange(a + 1, b, dtype=float)
    q_sum = S[-1] ** 2 / b ** 2 + np.sum(S[:-1] ** 2 * (2 * m + 1) / (m ** 2 * (m + 1) ** 2))

    # Q from (1.2). The coefficients are real, so z(-t) is the conjugate of z(t) and the
    # integral over the real line is twice the integral over t >= 0. For |t| > t_int,
    # |D(t)|^2 is replaced by its mean value, the diagonal sum of c_k^2.
    y = np.abs(z) ** 2
    trapezoid = dt * (y.sum() - (y[0] + y[-1]) / 2)
    mean_d2 = float(np.sum(c ** 2))
    q_curve = (2 / np.pi) * trapezoid + (2 / np.pi) * mean_d2 * (np.pi / 2 - np.arctan(t_int))
    return dict(t=t, z=z, q_sum=float(q_sum), q_curve=float(q_curve), mean_d2=mean_d2)


def report(res):
    return "\n".join([
        f"block a < k <= b: a = {A}, b = {B}",
        f"z(0) = D(0) = {res['z'][0].real:.4f}",
        f"mean value of |D(t)|^2 (sum of c_k^2) = {res['mean_d2']:.4f}",
        f"Q from the sum (1.1)                                   = {res['q_sum']:.4f}",
        f"Q from (1.2): curve for |t| <= {T_INT:g}, plus the tail beyond = {res['q_curve']:.4f}",
        f"relative difference = {abs(res['q_curve'] / res['q_sum'] - 1):.1e}",
    ])


def draw(res, t_plot=T_PLOT):
    plt.rcParams.update({
        "font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9,
        "xtick.labelsize": 7, "ytick.labelsize": 7,
        "xtick.direction": "out", "ytick.direction": "out",
        "axes.spines.top": False, "axes.spines.right": False,
        "pdf.fonttype": 42, "ps.fonttype": 42,
        "savefig.dpi": 400, "savefig.bbox": "tight",
    })
    t, z = res["t"], res["z"]
    keep = t <= t_plot + 1e-9
    tt, zz = t[keep], z[keep]

    fig, ax = plt.subplots(figsize=(5.0, 4.4))
    pts = np.column_stack([zz.real, zz.imag]).reshape(-1, 1, 2)
    seg = np.concatenate([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(seg, cmap="viridis", linewidths=0.6)
    lc.set_array(tt[:-1])
    lc.set_clim(0, t_plot)
    ax.add_collection(lc)

    z0 = zz[0]
    ax.plot([z0.real], [z0.imag], "o", ms=4, color="black", zorder=3)
    ax.annotate("start, $t=0$", (z0.real, z0.imag), xytext=(z0.real, -1.95), textcoords="data",
                fontsize=8, ha="left", va="center",
                arrowprops=dict(arrowstyle="-", lw=0.6, color="black", shrinkA=2, shrinkB=3))
    ax.plot([0], [0], "+", ms=7, color="#6B6B6B", zorder=3)

    ax.set_aspect("equal")
    ax.autoscale()
    ax.margins(0.04)
    ax.set_xlabel(r"$\mathrm{Re}\,z(t)$")
    ax.set_ylabel(r"$\mathrm{Im}\,z(t)$")
    cb = fig.colorbar(lc, ax=ax, shrink=0.8, pad=0.03)
    cb.set_label("$t$")
    return fig


def main():
    res = compute()
    print(report(res))
    fig = draw(res)
    out = Path(__file__).resolve().parent / "shell_spiral_v01.pdf"
    # Methods:
    # 1. mu(k) up to 10,000 by a sieve; dyadic block 5,000 < k <= 10,000.
    # 2. D(t) = sum over the block of mu(k) log k / k^(1/2+it), on a t-grid of step 0.005.
    # 3. Curve drawn: z(t) = D(t)/(1+it) for 0 <= t <= 40, coloured by t.
    # 4. Check of (1.2): (2/pi) times the trapezoid integral of |z|^2 over 0 <= t <= 200,
    #    plus the diagonal tail, against Q from the sum (1.1).
    fig.savefig(out, **SAVE_KW)
    plt.close(fig)
    print(f"wrote {out.name}")


if __name__ == "__main__":
    main()
