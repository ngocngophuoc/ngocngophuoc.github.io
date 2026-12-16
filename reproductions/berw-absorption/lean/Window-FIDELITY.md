# Checked finite labelled BERW window model (m3 / d3)

## Files

- `Window.lean`: standalone Lean 4 module, importing only `Mathlib`.
- `Audit.lean`: `#print axioms` checks for all claimed theorems.
- `check.sh`: serialized private build and audit using the swarm lock.
- `build.log`: output of the successful build and axiom audit.

Run `bash check.sh` from this directory. It resolves the repository root from the location `.ultramath/smxpx7b5w/m3`, builds `Window.olean` only in this directory's private `.build`, then checks `Audit.lean`. There is at most one Lean process at a time, under `/workspace/nucleus/work/projects/default/repo/.scratch/berw-abc/lean.lock`.

## Declarations and source fidelity

For manuscript Section 2 (`sec:windows`, especially the update description before Theorem B):

- `Window m ι` is an oldest-to-newest `Fin m` array of `Option ι`; `none` is a zero and `some i` belongs to family `i`.
- `initialWindow` labels each initial one by its exact position.
- `familyCount`, `occupancy`, `familyCount_initialWindow`, and `sum_familyCount` formalize `A_{i,n}`, `A_n`, their initial values, and `A_n = sum_i A_{i,n}`.
- `choiceMass`/`choice` construct an actual finite `PMF`: every occupied physical slot has mass `b`, every empty slot has mass zero, and the no-copy mass is the remainder. `sum_choiceMass`, `choice_apply_none`, and `choice_apply_some` prove normalization and the exact masses. Sampling is over slots, not over distinct labels.
- `advance` selects before shifting/removal and `step` maps this choice to a window PMF; `trajectory` iterates that Markov kernel.
- `occupancy_advance_balance` and `familyCount_advance_balance` are the exact deletion-plus-copy balances.
- `integral_copiedOne`, `integral_copiedFamily`, and `integral_familyCount_advance` prove the conditional birth means `b A`, `b A_i`, and the full one-step recursion `E[A_i'] = A_i + b A_i - oldest_i`.
- `exists_source_of_advance` and `not_mem_advance` prove that an extinct label cannot return.
- `birthParam_mul_le` and `bernoulliStep` specialize to copying probability `p / (m + 1)`. The sole parameter bound is `p ≤ 1`; positivity and the manuscript's further condition `p < 1` are not needed for this finite normalization lemma.

The discrete measurable structure on the finite parent-choice type is used only to state the Bochner-integral versions of expectations. It adds no probabilistic hypothesis.

## Audited mathematical status

This is a checked probabilistic model and a one-step prerequisite for R5/R6. It is **not** a proof of Theorem B (`R3`), Theorem C (`R11`), or the multi-time comparison estimate (`R5`). In particular it does not yet establish the all-time expected-count formula, the second-moment bound, the dependent/independent PGF comparison, renewal asymptotics, or any weak limit.

No externally cited theorem is used. No declarations weaken or replace the three main theorems. The successful audit reports only `[propext, Classical.choice, Quot.sound]` for every claimed theorem.
