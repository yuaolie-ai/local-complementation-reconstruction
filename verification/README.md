# Formal supplement

**Aolie Yu. Reconstructing partially labelled graphs from local complementations**

The papers are self-contained. This directory provides an optional, independently replayable formal proof. The name of each local declaration, its starting line and its reported logical dependencies are in [Theorems.csv](Theorems.csv). The table below lists entry points by topic. The English and Chinese papers have the same section numbers.

| Manuscript | Formal results |
|---|---|
| Main theorem | [`LC.bound_five`](HandProof.lean#L12288), [`LC.optimal`](HandProof.lean#L12291) |
| Lemma 1.1 | [`LC.fixed_graph`](HandProof.lean#L453) |
| Lemma 1.2 | [`LC.labeled_degrees`](HandProof.lean#L925), [`LC.twin_obstruction`](HandProof.lean#L776) |
| Proposition 1.3 | [`LC.align_frame`](HandProof.lean#L1179) |
| Section 2 | [`LC.score_agree`](HandProof.lean#L2218), [`LC.LM.weighted`](HandProof.lean#L3087), [`LC.Split.Project.equal`](HandProof.lean#L12401), [`LC.Pure.ordinary_count`](HandProof.lean#L2569), [`LC.Pure.flip_count`](HandProof.lean#L2556) |
| Lemma 2.1 | [`LC.Pure.Fill.formula_five`](HandProof.lean#L2729), [`LC.Pure.Fill.force_three`](HandProof.lean#L2788) |
| Proposition 3.1 | [`LC.ZM.active_iso`](HandProof.lean#L9026) |
| Lemmas 3.2–3.4 | [`LC.ZM.same_active`](HandProof.lean#L8179), [`LC.ZM.Double.unit_change`](HandProof.lean#L6926), [`LC.ZM.Double.bound`](HandProof.lean#L8640), [`LC.ZM.Cross.no_full`](HandProof.lean#L8557), [`LC.ZM.Cross.collision`](HandProof.lean#L8892) |
| Section 4.1 | [`LC.Split.detached_step`](HandProof.lean#L4999), [`LC.Split.extra`](HandProof.lean#L5075) |
| Section 4.2 | [`LC.Split.Anchor.direct`](HandProof.lean#L9850), [`LC.Split.Anchor.single_step`](HandProof.lean#L10553) |
| Sections 4.3–4.4 | [`LC.Split.PairCross.recover`](HandProof.lean#L9243), [`LC.Split.three_two_same`](HandProof.lean#L11115), [`LC.Split.three_two_mixed`](HandProof.lean#L11309), [`LC.Split.crossed`](HandProof.lean#L11334) |
| Section 5.1 | [`LC.Split.fresh_step`](HandProof.lean#L4978), [`LC.Split.force_links`](HandProof.lean#L5391), [`LC.Split.align_single`](HandProof.lean#L5437), [`LC.Split.same_profile`](HandProof.lean#L6392), [`LC.Split.align_profile`](HandProof.lean#L6340), [`LC.Split.no_line`](HandProof.lean#L6486) |
| Section 5.2 | [`LC.LM.triangle_impossible`](HandProof.lean#L2928), [`LC.LM.three_complete`](HandProof.lean#L11629) |
| Sections 5.3–5.4 | [`LC.LM.distinct_line`](HandProof.lean#L3964), [`LC.LM.Quad.complete`](HandProof.lean#L12219), [`LC.LM.with_line`](HandProof.lean#L12235) |
| Lemma 6.1 | [`LC.Shift.uncolored_five`](HandProof.lean#L4655) |
| Section 7 | [`LC.Split.stable`](HandProof.lean#L12283), [`LC.Exhibit.eleven`](HandProof.lean#L334), [`LC.not_bound_six`](HandProof.lean#L12297) |
| Corollary 7.1 | [`LC.prescribed`](HandProof.lean#L12300), [`LC.eleven_threshold`](HandProof.lean#L12449) |

## Scope

The formal statement quantifies over finite simple graphs and prescribed label sets. The outer bijection in the definition of a deck matches occurrences of cards. Each pair has its own isomorphism fixing the labelled vertices. The centres need not correspond. The threshold of five concerns the largest number of unlabelled vertices permitted uniformly over all orders with at least two labels. The threshold for order eleven concerns the minimum sufficient number of labels at that order.

The development proves the mathematical conclusions. A passage of text need not correspond to one formal declaration. For example, in Section 5.1 the paper uses the common edge counts when all colours are distinct. The formal proof for that case uses the matching of changed colour multisets to compare rows directly. Where the paper counts unordered edges, the formal proof often counts both orientations to avoid division. Where the paper writes an equality of multisets, the code often uses equality of sums of all natural-number-valued invariant functions or a permutation of occurrences.

## Replaying the proof

Use Lean 4.19.0 and the Mathlib revision pinned in `lakefile.toml`. The following commands assume that elan is installed and that the current directory contains the source.

```sh
lake update
lake exe cache get
lake env lean -j 8 -DwarningAsError=true HandProof.lean
```

Initial preparation requires access to the repositories and the cache or an equivalent local installation. No local proof modules other than `HandProof.lean` are required. The bundled logs were produced by invoking Lean directly against the pinned prebuilt Mathlib dependencies, first with eight threads and again with a single thread in a separate directory. The source digest and first exit code are in `HandProof.log`. The second run's raw output is in `Replay.log`.

Both runs succeeded. All 782 named theorems have explicit axiom reports. Their combined dependency list contains only `propext`, `Classical.choice` and `Quot.sound`. The proof uses structural case distinctions, local Boolean identities, arithmetic and polynomial manipulations. It does not search through all graphs, assignments of colours or permutations, or invoke a native evaluation oracle. The source, in addition to the axiom reports, is needed to check this distinction.

## Optional log audit

Run `python audit.py` to check the source digest and supplied reports and regenerate the CSV index. A new UTF-8 output log may be checked with `python audit.py fresh.log`. Check the compiler exit status as well. This audit is a consistency check on the logs and does not replace running Lean. Preserve the original source encoding and line endings when checking its digest.

