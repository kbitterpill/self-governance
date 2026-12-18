#!/bin/sh
# Set PATH and LEAN_PATH as in the source package README.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH for a Lean 4.33.0 Mathlib checkout first}"
src=$(CDPATH="" cd -- "$(dirname "$0")" && pwd)
build=$(mktemp -d)
cp "$src/"*.lean "$build/"
cd "$build"
printf 'Proof build directory %s\n' "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in StrictSaving GlobalStrictSaving CompactWitness Deviation SavingTest TwoDecisions StepDeviation BlockData BlockOrder BlockValue BlockOptimal BlockShape BlockSaving FirstZero BendDerivative NormalizeGain BendEnergy BendScalar BendSlope BendFactor LowSaving ReturnTest BoundaryFall BoundaryStep BoundaryTail BoundarySaving HoldSpreadPower HoldSpreadGap HoldSpreadLocal HoldSpread TailData VariableRatio VariableStair TailChoice TailValue TailNear TailClose TailUnion TailOriginal Benchmark DrawData DrawLimit DrawSeed DrawAdd DrawLong DrawFree DrawAll Proportional Signs DelayPaths; do
    lean -o "$name.olean" "$name.lean"
done
leanchecker --verbose StrictSaving GlobalStrictSaving CompactWitness Deviation SavingTest
leanchecker --verbose TwoDecisions StepDeviation BlockData BlockOrder BlockValue
leanchecker --verbose BlockOptimal BlockShape BlockSaving FirstZero BendDerivative
leanchecker --verbose NormalizeGain BendEnergy BendScalar BendSlope BendFactor
leanchecker --verbose LowSaving ReturnTest BoundaryFall BoundaryStep BoundaryTail
leanchecker --verbose BoundarySaving HoldSpreadPower HoldSpreadGap HoldSpreadLocal HoldSpread
leanchecker --verbose TailData VariableRatio VariableStair TailChoice TailValue
leanchecker --verbose TailNear TailClose TailUnion TailOriginal Benchmark
leanchecker --verbose DrawData DrawLimit DrawSeed DrawAdd DrawLong
leanchecker --verbose DrawFree DrawAll Proportional Signs DelayPaths
leanchecker --fresh --verbose DelayPaths
