#!/bin/sh
# Rebuild the Mathlib proofs in isolation. See README.md for prerequisites.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PATH="$HOME/.elan/bin:$PATH"
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$here/.." && pwd)
out="$here/.lake/build/lib/lean"
paper2_only=0
if [ "${1:-}" = --paper2 ]; then
  paper2_only=1
  shift
fi
root=${1:-${MATHLIB_ROOT:-}}
if [ -z "$root" ] && [ -r "$here/.lake/local-mathlib" ]; then
  root=$(cat "$here/.lake/local-mathlib")
  if [ -d "$root/../elan/toolchains" ]; then
    export ELAN_HOME="$root/../elan"
  fi
fi
if [ -z "$root" ] || [ ! -d "$root/Mathlib" ]; then
  echo "Pass the Mathlib checkout as the first argument. See lean/analysis/README.md." >&2
  exit 2
fi
cd "$root"
if [ "$(git rev-parse HEAD)" != 0c200c9b54fe785fbaeea52be8f47c60245788bc ] ||
   ! cmp -s lean-toolchain "$here/lean-toolchain"; then
  echo "This project uses Mathlib v4.37.0-rc2. See lean/analysis/README.md." >&2
  exit 2
fi
mkdir -p "$out/Shell" "$out/ShellAnalysis"
lean --version
mathpath=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$mathpath"
# Recompile the shared sources with the same Lean version as Mathlib.
for m in Finite Moment Phase Divisors Factors Multiplicity Coefficients Orthogonality \
    ClosePairs Counting Bridge Examples Ordered Aggregate Power Progression \
    WeightedPairs FixedModulus Rankin CloseMoment Sizes Exponents; do
  echo "Checking Shell.$m"
  lean -DwarningAsError=true -R "$base" -o "$out/Shell/$m.olean" "$base/Shell/$m.lean"
done
if [ "$paper2_only" = 1 ]; then
  application=""
  # Transitive analysis dependencies of the companion and its Paper 1 application.
  modules="Characters CloseProducts StripMass Energy07 Conductors07 EnergyBands07
    Critical08 Incidence08 Mass08 Multiplicity08 Rankin08 Total08 EnergyTransfer08
    Growth08 Smooth08 Proposition08"
else
  modules="Scale Endpoint Bins Dyadic Vertical Mertens BinCost Tail Transfer \
    Characters CloseProducts Expansion Localization Fourier PrimeMoment Bump Rescale Result \
    ShortCoeffs Short Markov Pieces \
    PrimeData PrimeBounds PrimeEstimates BandSizes BandGrowth BandDecay BandRounding \
    BandParams BandBudget UniformBand Prop31 \
    PrimeMass MajorantData MajorantSize Majorant CoverData StageOne \
    ShortStrip OrdinaryBudget StripMass LowerStrip OrdinaryTop \
    HighCost HighGeometry HighPoly HighRange HighPiece HighTop \
    LevelBudget LevelCover RoundTwo OrdinaryEndpoint Horizontal \
    PerronKernel PerronError PerronSeries Truncated LineShift \
    JensenCircle JensenZeros JensenLower ZetaDisk ZetaLower LowParameters \
    Contour MertensResults ScalarSeries CoeffTerm CoeffBridge Coefficient PaperV05 \
    Budget07 Tail07 Top07 LongCover07 Shell07 PaperV07 PaperV08 \
    Energy07 Conductors07 EnergyBands07 Critical08 Incidence08 Mass08 Multiplicity08 \
    Rankin08 Total08 EnergyTransfer08 Growth08 Smooth08 Proposition08 \
    FourierSum08 BandExpand08 BandOrder08 BandPairs08 BandWeight08 BandWindow08 \
    Nearby08 BandRange08 BandIntegral08 \
    Dispersion07 Gamma08 Bounds08 Coefficient08"
  # The integral in §4.2 uses Paper 2 Theorem 1 through its application.
  application="CoprimePairs08 SplitProduct08 SplitOrder08 ResidueMoment08 ReducedMoment08
    SplitGap08 CancelWeight08 NearbyCharacters08 CriticalIntegral08
    LowerScale08 ConductorRankin08 ConductorTotient08 ConductorMass08
    ConductorCover08 ConductorDyadic08 PrimitiveSieve08 SieveExponent08
    LowerBlock08 LowerSum08 LowerMoment08 TheoremTwo08
    MajorantKernel08 MajorantSeries08 MajorantPrimes08 MajorantEndpoint08 MajorantAnchor08
    MajorantReal08 MajorantCosine08 MajorantInverse08 MajorantOrigin08 MajorantShape08
    MajorantZeros08 MajorantTransfer08
    SharpShift08 SharpContour08 SharpEndpoint08 SharpAbsorb08 SharpVertical08
    SharpChoice08 SharpMoment08 SharpPerron08 SharpTransfer08
    SharpLevels08 SharpLocalize08 SharpCap08 SharpOutside08 SharpRatio08
    SharpCoarse08 SharpSummation08 SharpOrder08 SharpEdgeCost08 SharpTail08
    SharpFirst08 SharpProfile08
    EdgeFactorial08 EdgeScale08 EdgeWeights08 EdgeOrders08 EdgeLoss08 EdgeMesh08
    EdgeProduct08 EdgeJoint08 EdgeBands08 EdgeVariance08 EdgeAway08 EdgeShort08
    EdgeMajorant08 EdgeUnion08 EdgeTransfer08
    JointData08 JointCount08 JointExpand08 JointFlatten08 JointDiagonal08 JointWindow08
    JointShort08 JointResidues08 JointAbsorb08 JointRange08 JointDivisor08
    JointCancel08 JointLength08 JointVariance08 JointNearby08 JointMixed08 JointTransfer08
    ShiftRankin08 ShiftEuler08 ShiftWeight08 ShiftExponent08 ShiftBlock08
    ShiftSplit08 ShiftCover08 ShiftFull08 ShiftScale08 ShiftBudget08
    ShiftSmall08 ShiftResidue08 ShiftTransfer08
    PasData08 PasInput08 PasKernel08 PasSplit08 PasBins08 PasCoefficients08
    PasCount08 PasRanges08 PasGeometry08 PasCost08 PasBoxes08
    PasDiscrepancy08 PasTransfer08
    TaperData08 TaperExPoint08 TaperExcess08 TaperFlat08 TaperCovariance08
    TaperShape08 TaperShapeMono08 TaperTail08 TaperInvPair08 TaperInverse08
    TaperTests08 TaperZeros08 TaperPrimes08 TaperFormula08 TaperGamma08
    TaperEdge08 TaperOrigin08 TaperCost08 TaperPowers08 TaperScale08 TaperBudget08
    TaperLevel08 TaperPartition08 TaperGrid08 TaperLinear08 TaperInputs08
    TaperBands08 TaperTransfer08
    PrimePsi08 PrimeWindow08 PrimeIntervals08 PrimeIntegral08 PrimePerturb08
    PrimeCoeffTerm08 PrimeCoeffSeries08 PrimeSigned08 PrimeScalar08 PrimeProfile08
    PrimeVariance08 PrimeTransfer08
    ShortGrid08 ShortRate08 ShortMass08 ShortFactor08 ShortJoin08
    ShortBudget08 ShortTransfer08"
fi
for m in $modules Paper2Data Paper2Energy Paper2Factors Paper2Divisor \
    Paper2Dilations Paper2Collision Paper2Modular Paper2Smooth Paper2Lower \
    Paper2Euler Paper2Rankin Paper2Upper \
    Paper2Average Paper2DivisorLimit Paper2Edges Paper2OffDiag Paper2Modulus \
    Paper2Triple Paper2Dense Paper2Popular Paper2Common Paper2Paths \
    Paper2Difference Paper2BSG Paper2Selection \
    Paper2Rows Paper2Translate Paper2Overlap Paper2Projection Paper2Refinement Paper2Quotient \
    Paper2RowBounds Paper2Neighbours Paper2Residues Paper2Construction Paper2Section32 \
    Paper2Iteration Paper2Thresholds Paper2Reduction Paper2Bourgain Paper2Section33 \
    Paper2Products Paper2 \
    Paper2WideFactors Paper2WideBand Paper2WideDivisor \
    Paper2WideRange Paper2WideLimit Paper2WideLower Paper2WideEuler Paper2WideUpper \
    Paper2WideRankin Paper2WideCount Paper2WideCorollary Paper2Wide \
    Paper2LocalData Paper2LocalStop Paper2LocalSplit Paper2LocalPoint \
    Paper2LocalParseval Paper2LocalSum Paper2LocalOverlap Paper2LocalIntegral \
    Paper2LocalRadius Paper2LocalLimit Paper2LocalPowers Paper2LocalRows Paper2Local \
    Paper2PointData Paper2FactorOrder Paper2FactorRange Paper2FactorPairs \
    Paper2PhaseFiber Paper2PhaseArc Paper2KernelGeom Paper2Kernel Paper2PointBilinear \
    Paper2PointPowers Paper2PointCombine Paper2PointLimit Paper2PointMobius Paper2Point \
    Paper2MomentCoverDirichlet Paper2MomentCover Paper2MomentPowers \
    Paper2MomentIntegral Paper2MomentSum Paper2Moments Paper2Fourth Paper2FourthLower Paper2Six $application; do
  echo "Checking ShellAnalysis.$m"
  lean -DwarningAsError=true -R "$here" -o "$out/ShellAnalysis/$m.olean" \
    "$here/ShellAnalysis/$m.lean"
done
lean -DwarningAsError=true -R "$here" -o "$out/ProjectAudit.olean" "$here/ProjectAudit.lean"
echo "Auditing Paper 2 and checking its application to Paper 1"
lean -DwarningAsError=true -R "$here" "$here/TestsPaper2.lean"
echo "Paper 2 checks passed. Lemma 2.4 and Theorems 4–6 use no additional hypotheses."
echo "Theorems 1 and 2 and Corollary 3 assume Bourgain's theorem."
if [ "$paper2_only" = 1 ]; then exit 0; fi
lean -DwarningAsError=true -R "$here" "$here/Audit.lean"
echo "Checking weighted pairs, Theorem 2, Appendix A and the deductions in §§6–8"
lean -DwarningAsError=true -R "$here" "$here/Tests.lean"
echo "Mathlib checks passed. Paper 1 Theorem 2 assumes Bourgain and the multiplicative large sieve."
echo "The Mertens order also assumes RH and Lemma 2.1, or RH and two uniform estimates for sums over zeros."
echo "Below 1/2 the §6.1 residue and §6.2 mixed-moment estimates use only the multiplicative large sieve."
echo "Lean derives the §6.1 large-conductor discrepancy from Pascadi’s triple convolution estimate."
echo "The §7 gamma taper uses RH and the two uniform zero estimates."
echo "Lean proves the gamma prime variance for each fixed band without additional assumptions."
echo "Lean proves the short-strip budgets for the gamma coefficients."
echo "Paper 1 Theorem 1 and Corollary B.3 use RH, CompletedComparison, WeilEstimate, Bourgain, MultiplicativeLargeSieve and Pascadi."
