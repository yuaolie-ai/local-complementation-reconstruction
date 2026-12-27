# Reconstructing partially labelled graphs from local complementations

**Aolie Yu** · [DOI 10.5281/zenodo.25681733](https://doi.org/10.5281/zenodo.25681733)

[Paper homepage](https://yuaolie-ai.github.io/local-complementation-reconstruction/) · [中文论文主页](https://yuaolie-ai.github.io/local-complementation-reconstruction/zh.html) · [BibTeX](https://yuaolie-ai.github.io/local-complementation-reconstruction/paper.bib)

[English paper (PDF)](Yu_Local_Complementation.pdf) · [中文论文（PDF）](Yu_Local_Complementation_ZH.pdf) · [Lean proof and verification instructions](verification/README.md)

For each vertex of a finite simple graph, complement the subgraph induced by its open neighbourhood. Keep every vertex, but forget which vertex was used for each operation. How many vertex labels must persist across the resulting cards to recover the original graph?

**Main result.** Fix any set of at least two labelled vertices. If at most five vertices are unlabelled, the multiset of cards determines the graph up to an isomorphism fixing each label. Five is the best uniform bound. At order eleven, six labels are necessary and sufficient for a guarantee over all graphs.

The sharpness example starts with the triangular prism and the six-vertex wheel. Add five labelled isolated vertices to each graph. The two graphs remain nonisomorphic, yet their multisets of cards agree.

## 部分标号图的局域补卡片重构与五点最优界

对有限简单图的每个顶点分别作一次局域补，保留所有顶点，隐去每张卡片的操作中心。任意预先指定至少两个标号顶点，只要未标号顶点至多有五个，卡片多重集就唯一确定原图的保标号同构类。五是对所有阶数都成立的最优统一上界。对于十一阶图，保证重构所需的最少标号数恰为六。

中英文论文均给出完整的数学证明。形式化证明、定理对应表和复核步骤单独收录在 [verification](verification/README.md) 目录中。

## Citation / 论文引用

English preprint on Zenodo (v1) · 英文预印本（第 1 版）

> Yu, A. (2026). *Reconstructing partially labelled graphs from local complementations*. Zenodo. [https://doi.org/10.5281/zenodo.25681733](https://doi.org/10.5281/zenodo.25681733)

[BibTeX file / 引用文件](https://yuaolie-ai.github.io/local-complementation-reconstruction/paper.bib)

```bibtex
@misc{yu2026local,
  author    = {Yu, Aolie},
  title     = {Reconstructing partially labelled graphs from local complementations},
  year      = {2026},
  publisher = {Zenodo},
  note      = {Preprint, v1},
  doi       = {10.5281/zenodo.25681733},
  url       = {https://doi.org/10.5281/zenodo.25681733}
}
```

## Files

| Material | Links |
| --- | --- |
| English manuscript | [PDF](Yu_Local_Complementation.pdf) · [LaTeX](Yu_Local_Complementation.tex) |
| 中文稿 | [PDF](Yu_Local_Complementation_ZH.pdf) · [LaTeX](Yu_Local_Complementation_ZH.tex) |
| Formal proof | [Lean source](verification/HandProof.lean) · [Theorem index](verification/Theorems.csv) |
| Verification | [Replay instructions](verification/README.md) · [First run](verification/HandProof.log) · [Second run](verification/Replay.log) |

The [SHA-256 manifest](SHA256SUMS.txt) covers both manuscripts, their sources and all eight files in the formal supplement. Run `sha256sum -c SHA256SUMS.txt` from the repository root to check these files on systems with GNU Coreutils.

