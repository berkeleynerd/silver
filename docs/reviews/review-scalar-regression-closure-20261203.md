# Independent final regression acceptance — 2026-12-03

Verdict: all 874 final regression identities have applicable successful evidence
on inspected final proof and Rosetta bytes: 832 retained original successes and
42 fresh successes. The final proof snapshot is
`d5ad252c3851d2ce365a5aadc0e496d0b2e4a96f`; inspected HEAD is
`b0a484f79ecb5b7e3d3ffd87c686bd44af70bcda`, plus reviewed final metadata and
public-document working-tree bytes.
The acceptance addendum below supersedes the initial pending conditions.
The final-document addendum closes that follow-up. The original full run remains failed.

This resumes the bounded owner-authorized #444/#465/#470 applicability review
for PR #466. Selected role: GPT-6.1 Sol High; runtime model/effort and token/cost
telemetry are not independently exposed. Actual analysis is read-only on Linux
x86_64, CPUs 0–7. This subthread launched no test, proof, build or managed run,
reserved no workers and made no tracked or GitHub changes. Its only new outputs
are this scratch report and adjacent JSON. The prior applicability report is
preserved. CLI memory was not updated. First instrumented review timestamp:
2026-12-03 15:51:42 UTC; final accepted-byte check was 16:05:59 UTC, an
instrumented review window of 14 minutes 17 seconds. This is elapsed review
observation time, not model compute or billable time. Token/cost measurements
are unavailable.

## Final-byte applicability

A separate AST traversal again resolves imported module aliases, declared
classes and inherited methods to exactly 874 distinct test identities, equal
to the retained census with no duplicates, omissions or extras. All 65 discovered
test-source hashes still match the census except the previously reviewed single
audit-fixture method. No test, script, source, sample, catalogue or Rosetta byte
has changed since the initial c72edbc9 applicability snapshot. The only relevant
input changes since then are ComposeContractSourceCandidate.lean and
PredicateSourceBridge.lean; the latter joins adjacent documentation comments.
Both are production proof inputs covered by the required source-policy/platform
refresh. Neither is used by a retained independent fixture.

All 48 concrete independent Lean fixture dependencies still match the frozen
original donor, including generator, Lake configuration, toolchain, native
project file, lexer/witness/auditor/output-source modules and every source-binding
provider. Scripts (10), samples (103), catalogue (one), and the library-policy
fixture directories (21 advisory-auditor and 74 bounded-library files) also
match the donor exactly. The prior report records why the annotation-only native
source delta retains executable/sample results and why the adapted audit fixture
adds exactly one affected identity. Those dependency conclusions remain valid.

The independent terminal-log census confirms the original full run
`20261202T131914-f4affa55c834` remains failure: 873 identities, 869 ok, three
FAIL and one ERROR. The initializer `20261203T003033-ab0362873591` and counted-bound
`20261203T003049-7272da2061bc` runs remain successful with one and four identities.
Their applicable dependencies remain unchanged. Fresh final source/platform/audit
and Rosetta results must replace the prior results for the same identities.

## Measured stack-setting exception and replacement

Run `20261203T154916-eeaa579bd0ae` selects exactly the required 25 identities,
with eight automatic workers and affinity CPUs 0–7. All 2,856 prepared inputs
match live delivery, with no missing input. While the run was live I directly
read `/proc/1092085/limits` and `/proc/1092088/limits`: both the managed dev.py
parent and unittest child had an 8,388,608-byte soft stack, unlimited hard stack.
Both processes had CPU affinity 0–7. The run event itself has no stack field.

development.md directs a 16 MiB stack before Linux native regression/compiler
checks. I immediately alerted the lead. The lead confirmed that this invocation
will remain additional evidence and will be excluded from the final 25-test
acceptance basis, then authorized a replacement of the same selectors after
workspace release with measured 16 MiB parent/child stacks. Final Rosetta will
also use 16 MiB. This is a setting correction, not an identical-success rerun
without a reason. The adjacent JSON preserves the original measured exception.

## Closing conditions

Verify terminal success, the exact selected/logged identity sets and no skips,
failures or errors for the replacement 25 and Rosetta12 runs. Compare their
captured relevant inputs to final delivery and independently verify the live
launch settings. The expected disjoint composition is 832 applicable original
successes plus one initializer, four counted-bound, 25 proof-dependent and
12 final Rosetta fresh successes, totaling 874. This count is not yet accepted.

The lead reports complete Lean run `20261203T154755-d65493df8f4c` passed. I read
its successful terminal event at 15:48:50.669649 UTC, duration 49.171 seconds;
complete Lean/source/native assurance acceptance is outside this test-composition
review and remains distinct from regression acceptance.

## Successful final acceptance addendum

Replacement `20261203T155436-cce31f307344` terminated successfully at
2026-12-03 15:59:27.133220 UTC. The unittest footer reports 25 tests in 276.419
seconds, OK; managed duration is 284.232995088 seconds. I independently compared
the exact 25 command selectors, the 25 logged identities and the required set
recorded in the prior JSON: all agree, without omissions, extras, duplicates,
skips, failures or errors. Failure metadata is empty. The run uses eight automatic
workers and affinity CPUs 0–7. I directly measured a 16,777,216-byte soft stack,
unlimited hard stack and that affinity in managed parent PID 1094296, unittest
child PID 1094369 and native fixture Lake PID 1094480. The audit-fixture identity
passed while retaining both original private-axiom rejection drivers.

At completion all 2,856 captured inputs matched delivery, with none missing.
After final Rosetta edits, exactly one captured input differs:
rosetta/coverage.json. None of the selected 25 methods or their fixtures reads
that file. Its final bytes are covered by the separate fresh Rosetta result;
this unrelated metadata delta does not invalidate the 25 successes. The earlier
8 MiB invocation ultimately passed but remains additional evidence excluded
from this accepted composition; the replacement's recorded repeat reason names
the documented stack correction.

Rosetta `20261203T160115-90e6b1ca9f27` terminated successfully at
2026-12-03 16:01:34.547340 UTC. Its selected file contains exactly the required
12 Rosetta identities, and the logged set matches exactly, all ok without
duplicates, skips, failures or errors. The footer reports 12 tests in 4.539
seconds, OK; managed duration is 12.20897522 seconds. All 2,856 captured inputs
match final delivery, with none missing. It uses eight automatic workers and
affinity CPUs 0–7. My prearmed watcher directly measured managed parent
PID 1096468 at a 16,777,216-byte soft stack, unlimited hard stack, CPUs 0–7.
The invoking resource JSON records the same setting. The watcher window ended
before unittest launch; its child's limit was not directly observed. The
unchanged dev.py subprocess launch inherits the measured parent limit and
contains no RLIMIT_STACK modification. This distinguishes direct observation
from the child's qualified inheritance. No independent child telemetry is claimed.

The final Rosetta coverage delta changes exactly Function definition, Named
parameters and Tau function. Each new review object preserves its complete
previous object exactly under previous, including earlier nested history.
assess.js changes only introductory comments; executable content is identical.
The three regenerated task pages reflect this metadata. Render
`20261203T160049-e687acc47f95` also has a successful terminal event; the lead's
render output reports 1,782 cached tasks. No sample source or catalogue changed.
The deterministic full-coverage rendering test exercises the actual current
refresh.py, manifest and coverage inputs.

The independently verified final composition is disjoint and complete:

| Evidence basis | Exact run | Final identities |
| --- | --- | ---: |
| Applicable original successes retained | `20261202T131914-f4affa55c834` | 832 |
| Fresh nominal-array initializer | `20261203T003033-ab0362873591` | 1 |
| Fresh counted-bound controls | `20261203T003049-7272da2061bc` | 4 |
| Fresh source/platform/audit fixture | `20261203T155436-cce31f307344` | 25 |
| Fresh final Rosetta fixtures/render checks | `20261203T160115-90e6b1ca9f27` | 12 |
| Total | | 874 |

Every original failing/error identity lies in the successful final 25 set.
The adjacent JSON enumerates all groups and preserves exact terminal records,
commands, settings, input comparisons, timestamps and artifact hashes. This is
Linux regression-result composition, not a fresh successful complete-suite run,
native macOS evidence, or complete assurance acceptance. No remaining affected
identity was found. Final delivery-document edits are the remaining applicability
follow-up; they need no test rerun unless they change an actual test input.

Final accepted native.log / events.jsonl SHA-256 values:

- Final25: `c833618104a69a9960e044b0565017cfa65d1508dea5983a75e02604eb6e5e70` /
  `b20483a16db7696badc88fcf32ca044dc2f9df9a1b6ca510acfcc87b735912ee`.
- Rosetta12: `706ab9ca9a3ade3bf4bd1cf811e5de005deee1885e1e57658044f32237b300e3` /
  `8dbfded426aa36f6477b688ef3bb71b121fd23ced608886a1a6c51ce0e9cc174`.

## Final-document applicability and closing verdict

I read the final changes to README.md, language.md, roadmap.md,
docs/assurance.md, docs/trusted-boundary.md, the capability record's Delivery
assurance and validation section, the scalar-expression Rosetta assessment,
assess.js, coverage.json and all three generated task pages. Their 12 exact
file hashes are preserved in the adjacent JSON. The documentation accurately
distinguishes the failed original run, 832 retained/42 fresh composition,
the additional 8 MiB run, accepted 16 MiB replacement and final Rosetta results.
The proof/source-endpoint and universal-assurance descriptions are assessed by
the separate critical delivery review; this bounded review accepts their test
evidence description, not a new proof argument.

The public-document changes introduce no test dependency. The only changed
README consumed by the Rosetta tests is rosetta/README.md, whose bytes are
unchanged. No test/script/generator reads the other changed public documents.
The assessment Markdown and three generated pages are outputs or linked
explanations, not newly selected fixture inputs. assess.js remains comment-only.
Expected new review/evidence records and dated session-memory status are
administrative and outside the concrete policy fixture directories already
checked. They do not invalidate the accepted tests.

At 16:05:59 UTC, all 65 recorded Python test-source hashes remained unchanged.
The final Rosetta run still matched every one of its 2,856 captured inputs;
the final25 run still differed only in the unrelated, freshly covered
rosetta/coverage.json. No additional affected identity, missing required test,
failure or unresolved regression applicability condition remains. The accepted
inventory is exactly **832 retained + 42 fresh = 874 unique identities** on
these inspected inputs. This closes the regression/sample-test composition
requirement under development.md. Complete native/Lean assurance and independent
delivery acceptance remain separately evidenced, and this review makes no
feature-merge or additional platform-validation claim.

### Retained evidence

The delivery lead archived the JSON alongside the regression packet. A
subsequent readback records the completed reviewer turn, six prose edits
and the final comparison of the captured test inputs.
[Reviewer JSON](../evidence/scalar-expression-calls-444-20261130/regression-20261203/final-acceptance.json.gz)
[Delivery readback](../evidence/scalar-expression-calls-444-20261130/regression-20261203/final-input-and-review-readback.json.gz)
