# Original Bundle endpoint review

The independent read-only reviewer found no blocking issue in the two endpoint
wrappers, under the documented native-interpretation and external-tool
assumptions. This is a static review; managed validation remains separately
recorded for the actual final dependency closure.

| Reviewed file | SHA-256 |
| --- | --- |
| `proof/Silver/ApplicationPackageOriginalToolAssurance.lean` | `865a810a9df5e54eb8623dd063f4ab7eadcb7f627cd9a01263918d12f63d90b4` |
| `proof/Silver/ApplicationPackageOriginalSourceAssurance.lean` | `aa57523426d75cd351e3682aa7dc6f8bf5c3e08f6ac6d67ecbdf3fc894739350` |

The actual-source endpoint derives checking, semantic safety, original
initialization, header bounds and runtime safety from native acceptance. These
are conclusions rather than additional accepted-program premises. The source
inventory includes raw specification and private-state headers, every package
routine's local headers, Main and local-callable scalar headers from #428, and
the existing initializer, body and library obligations. The reviewer matched
the #428 helper hashes to their retained evidence. `checks_exact` and the finite
discharge theorem cover the combined list.

Parsing, generation and building retain the original Bundle index. Runtime
safety covers every argument list; pipeline execution covers every modeled
environment, including returning output failures. Healthy output is a separate
conditional conclusion.

`OriginalTools.ToolContract.generationFaithful` establishes that each emitted
check refines a source schema. It permits empty or subset generation and does
not establish complete physical generation. This is the same contract as
`Current.ToolContract`: complete GNATprove generation and applicable static
elimination remain the explicit producer premises in `docs/assurance.md`.
The endpoint must not be described as proving GNATprove's completeness.

The review compared the two exact files to the prior successful focused
ToolAssurance run `20261128T053009-4006d59f4aab` and the retained final
SourceAssurance candidate. That earlier success does not replace the refreshed
dependency check or the pending actual-source check. The separate 26-file
Actual_Name_Step review remains the disposition of repair `11258fb9e6`.

The reviewer selected Astra Max; the exact review agent's session metadata
confirmed `gpt-6-astra` at `max`. Agent elapsed time, tokens and cost were not
collected. The reviewer made no edits or proof runs. CLI memory was not updated;
the live harness goal was absent.

## Corrected wrapper elaboration

The first combined source attempt reached the endpoint and exposed missing
namespace qualifications for both reader identities and an invalid mixed
existential binder. Its other source targets continued on frozen inputs. The
preceding static review did not establish elaboration.

The isolated correction qualifies both references as
`ApplicationPackageBodies.SourceSyntax.sourceReaders`, both program types as
`OriginalTools.Program`, and explicitly types the existential artifact and step
count as `Artifact` and `Nat`. Independent Astra Max review found no blocking
issue: these are the imported theorem's reader identities, the original Bundle
index, and the types already required by `Pipeline`. Assumptions, complete
input domains, #428 obligations, discharge and runtime/failure conclusions
remain unchanged in intent.

The final SourceAssurance hash for this correction is
`0e3614aa70d5a9c1ae42036968727b64f848f461df6c9faad6a61171c112e68d`.
ToolAssurance retains the hash above. Managed focused run
`20261128T090550-cd10573f9e59` then passed the corrected endpoint and its imported
declarations, with a fresh 178,374-declaration audit. This successful elaboration
and audit are separate from the static review. The original combined attempt
retains the earlier failed wrapper bytes and is not retroactively a pass.
