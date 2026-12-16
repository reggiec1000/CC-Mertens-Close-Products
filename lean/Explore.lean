import Shell

/-! Run a small instance of Examples.verified_count. Values are natural numbers. -/
open Shell Shell.Examples

private def runCase (P r ℓ n D : Nat) : IO UInt32 := do
  if P ≤ 1 then
    IO.eprintln "The theorem needs P > 1."
    return 2
  if 2^r * D * P^ℓ > P^r then
    IO.eprintln "The sufficient size condition 2^r * D * P^ell ≤ P^r fails. No conclusion."
    return 2
  let mods := products P ℓ
  let actual := nearby P r n D
  let bound := upper P ℓ n D
  let gs := Bridge.commonFactors n D
  IO.println s!"P={P}  r={r}  ell={ℓ}  n={n}  D={D}"
  IO.println s!"Band primes                 {primes P}"
  IO.println s!"Distinct smaller products   {actual}"
  IO.println s!"Candidate occurrences       {Bridge.candidates n D mods gs}"
  for g in gs do
    for d in mods do
      for h in Counting.offsets (n/g) (D/g) d do
        IO.println s!"  g={g}  d={d}  h={h}  candidate={g * (n/g - h)}"
  IO.println s!"Distinct product count      {actual.length} ≤ {bound}"
  IO.println s!"Upper bound with orderings  {bound * Multiplicity.factorial r}"
  if actual.length > bound then
    IO.eprintln "Unexpected disagreement with verified_count."
    return 1
  return 0

def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [] => runCase 31 2 1 529 2
  | [some P, some r, some ℓ, some n, some D] => runCase P r ℓ n D
  | _ =>
    IO.eprintln "Usage: ./check.sh [P r ell n D]  (small natural numbers)"
    return 2
