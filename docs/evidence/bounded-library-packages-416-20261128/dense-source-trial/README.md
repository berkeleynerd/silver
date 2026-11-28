# Single dense-candidate memory trial

`ComposeBooleanArraySourceCandidate` hit the 8192 MiB kernel limit in the
original source batch. Its older retained artifact was inapplicable because
captured source/dependency inputs differed. One isolated 16384 MiB trial,
`20261128T071224-1afc74ff6105`, passed: the target built in 471 seconds and a fresh
axiom audit covered 15,516 declarations using only the permitted foundations.
The managed duration was 492.408 seconds. Linux x86-64 used four automatic
workers/four threads per process and CPU affinity 2, 3, 6, 7. Only this one dense
candidate ran at the larger limit, alongside the preserved original batch.

The evidence, log, events and source recheck were retained before the subsequent
[Hidden_Word semantic repair](../hidden-word/README.md). All 1,767 captured inputs
and both tools matched at that boundary. The candidate's import closure includes
`FunctionDeclarationAdmission`, which that repair changes. This historical
success therefore informs the memory strategy; it is **not current final-input
source assurance**, and its artifact cannot be asserted reusable without the
normal final source/dependency/tool checks. No independent kernel replay ran.

The independent Astra Max diagnostic also found that several remaining failing
header leaves already consist of one exact equality. Factoring monolithic files
alone cannot fix those per-fact limits. After semantic repairs stabilize, the
next small discriminator is one isolated failing spec leaf at 16384 MiB. If it
still fails, reassess source reduction/normalization before another large
candidate retry. Do not launch parallel dense 16384 MiB jobs under the existing
allocation policy. Complete source and native assurance remain pending.
