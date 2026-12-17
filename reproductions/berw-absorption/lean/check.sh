#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Serialise heavy campaign builds without changing the shared Lean toolchain.
lockdir="$(cd ../../.. && pwd)/.scratch/berw-abc"
mkdir -p "$lockdir"
if [[ ${1:-} != --local ]]; then
  exec flock "$lockdir/lean.lock" "$0" --local "$@"
fi
shift

# Clean rebuild: no stale .olean can make the audit pass.
rm -rf .build
mkdir -p .build/Berw
modules=(
  Berw/Defs
  Berw/Window
  Berw/Thresholds
  Berw/Activity
  Berw/Variance
  Berw/Tails
  Berw/InfiniteActivity
  Berw/ActivityLimit
  Berw/Recurrence
  Berw/Geometric
  Berw/Comparison
  Berw/Bounded
  Berw/FamilyMoments
  Berw/PolynomialComparison
  Berw/ConditionalComparison
  Berw/ObservationPGF
  Berw/PGFMoments
  Berw/TrajectoryMean
  Berw/TrajectorySecondMoment
  Berw/MultivariateObservation
  Berw/TheoremCProcess
  Berw/TheoremCObservations
  Berw/TheoremCStep2
  Berw/TheoremCStep2Approx
  Berw/TheoremCHighest
  Berw/TheoremCHighestTopology
  Berw/Renewal
  Berw/RenewalMass
  Berw/RenewalBounds
  Berw/RenewalFamily
  Berw/ResidualLife
  Berw/ResidualTilt
  Berw/RenewalPhi
  Berw/TiltRoot
  Berw/RenewalKernel
  Berw/TheoremCLaplace
  Berw/TheoremCStep1
  Berw/RandomWindow
  Berw/RandomWindowMixing
  Berw/RandomWindowGumbel
  Berw/ResidualStep2Complete
  Berw/Weights
  Berw/Lambda
  Berw/R24OppositeEnds
  Berw/Approximations
  Berw/Dupper
  Berw/GlobalAbsorption
  Berw/RenewalTail
  Berw/PhiDenominator
  Berw/Dsharp
  Berw/R10Submission
  Berw/R27
  Berw/R8Activity
  Berw/ActualActivity
  Berw/R8ActualLate
  Berw/EarlyActivity
  Berw/R8ActualLateMain
  Berw/R8Complete
  Berw/R10Dependent
  Berw/Initial
  Berw/MittagLeffler
  Berw/GammaRatio
  Berw/RpowUI
  Berw/FullHistory
  Berw/FullMoments
  Berw/FullConvergence
  Berw/FullMomentLimits
  Berw/FullUI
  Berw/FullProfile
  Berw/FullEmpirical
  Berw/R18FullHistory
  Berw/SwitchedWindow
  Berw/FullMGF
  Berw/R17Switched
  Berw/R20FirstStep
  Berw/R20MomentsComplete
  Berw/R16Cox
  Berw/R16CoxCount
  Berw/R16SampledPosition
  Berw/R2Explicit
  Berw/R2Law
  Berw/R24TimeRate
  Berw/TheoremACumulants
  Berw/R19TailMoments
  Berw/TheoremB
  Berw/FixedWindowPGF
  Berw/R18LeftAsymptotic
  Berw/SwitchedRightTail
  Berw/R18Tail
  Berw/UniversalGumbel
  Berw/TheoremCSelectedAverage
  Berw/R16SpatialPPP
  Berw/TheoremCTightness
  Berw/MarkedPPP
  Berw/CompactMoments
  Berw/TheoremCCompactLimit
  Berw/TheoremCFiniteStaircase
  Berw/TheoremCVagueTightness
  Berw/TheoremCVagueAssembly
  Berw/GlobalMarkedPPP
  Berw/R16GlobalCox
  Berw/R16DisappearanceTransport
  Berw/R16ActualCoxTransport
  Berw/R16SwitchedProfile
  Berw/R16FiniteTailLimit
  Berw/R16VagueTightness
  Berw/R16ConditionalPackage
  Berw/R16IntensityAlignment
  Berw/R16HighestTransfer
  Berw/TheoremCHeightIntegral
  Berw/TheoremCPeriodicTails
  Berw/TheoremCCompactTailPPP
  Berw/TheoremCActualGlobalLimit
  Berw/TheoremCSequenceApprox
  Berw/TheoremCLaplaceTopology
  Berw/TheoremCGlobalVague
  Berw/R16ActualTailVectorLimit
  Berw/HighestSingleAtom
  Berw/TheoremCTargetTransform
  Berw/TopologicalStep2
  Berw/ActualDisappearanceLaplaceMeasurable
  Berw/TheoremCActualVectorGlobal
  Berw/TheoremCCompactSupportLimit
  Berw/FiniteVagueTests
  Berw/GlobalTargetTightness
  Berw/AlternativeLaplace
  Berw/TheoremCVagueLawAssembly
  Berw/CompactMetricVague
  Berw/VagueClassMeasureEquiv
  Berw/VagueClassMassSection
  Berw/NetworkBorel
  Berw/Phase85Network
  Berw/ReducedAssembly
  Berw/Phase85Assembly
  Berw/External
  Berw/Audit
  Berw
)
for module in "${modules[@]}"; do
  echo "BUILD $module"
  LEAN_PATH=".build${LEAN_PATH:+:$LEAN_PATH}" \
    lean -R . -o ".build/${module}.olean" "${module}.lean"
done

echo "AUDIT Berw/Audit.lean"
LEAN_PATH=".build${LEAN_PATH:+:$LEAN_PATH}" \
  lean -R . Berw/Audit.lean > audit.txt 2>&1
cat audit.txt

echo "FORBIDDEN-TOKEN SCAN"
if rg -n --glob '*.lean' '\b(sorry|admit|native_decide|axiom)\b' .; then
  echo "Forbidden proof placeholder or project axiom found" >&2
  exit 1
else
  echo "PASS: no sorry/admit/native_decide/axiom tokens in Lean sources"
fi

echo "PASS: clean build and axiom audit completed"
