# Explicit native arithmetic grouping and source correspondence

The integration lead authorized minimal source grouping for the arithmetic
advisories exposed by the interrupted #416 native checkpoint. Native commit
`fe98c02480e9da43e04e50fc8416561e1bf9261e` adds nine parenthesis pairs around
the existing left operands, preserving Ada's left association. The separate
driver repair is `ce9614e5de077415cbe16f9d4c8efe830d45bb8e`. The native thread
owns those implementations and their complete-contract and final audit gates.

## Correspondence inventory

The four source-bound native files require seven handwritten Lean changes and
four regenerated certificates. In these source-bound changes, no model domain,
contract predicate, source inventory or arithmetic operation changes.

| Native input | Existing correspondence updated |
| --- | --- |
| `silver_application_units.ads` | Complete `ApplicationUnitsSourceShape.spec` pin, all three affected groups in the complete `Pack` header in `ApplicationUnitsSourceChecks`, and `ApplicationUnitsSpecCertificate`. |
| `silver_application_units.adb` | Two `.group` nodes in `ApplicationUnitsExpressions.packBody`, complete `ApplicationUnitsSourceShape.body` pin, and `ApplicationUnitsBodyCertificate`. |
| `silver_function_bindings.ads` | One `.group` node around the existing subtraction in `FunctionBindingsNativeExpressions.validMetadataBody`, the complete specification pin in `FunctionBindingsSourceChecks`, and `FunctionBindingsSpecCertificate`. |
| `silver_procedure_bindings.ads` | The corresponding `.group` node, complete specification pin and generated certificate in the three procedure-binding files. |

The complete native token sequences change only by the expected parentheses:
application-units specification 797 to 803 tokens, body 275 to 279, function
specification 830 to 832, and procedure specification 833 to 835. The unchanged
official generator produced each complete certificate in isolated scratch with
its source link resolving to the authoritative checkout; those four outputs
were copied intact. Other generated candidates remain unchanged.

`silver_application_report_metadata.ads` adds the other two parenthesis pairs
(1,948 to 1,952 tokens). It and `silver.adb` have no existing direct Lean source
binding; both remain captured native/provenance inputs. Their native validation
is separate from the four source-bound files above.

## Preserved semantics and focused checks

The typed trees already use the original left association. Each added `.group`
renders parentheses and evaluates to its child. Existing well-formedness and
scope checks admit these explicit groups. The unchanged `packBody_meaning`
statement covers arbitrary source values, including arbitrary bounds and empty
bytes. The unchanged function/procedure `validMetadata_meaning` statements keep
their existing complete typed-metadata and arbitrary interpreted-primitive
domains. Neither a success-only restriction nor an additional arithmetic
assumption is introduced.

The first focused batch checked `ApplicationUnitsEquations`,
`FunctionBindingsNativeEquations` and `ProcedureBindingsNativeEquations`
together. Their static import closures have 7, 24 and 25 modules and no source
certificates. After focused model success, the second batch checked their three
complete `SourceBridge` modules together; their closures have
113, 33 and 35 modules, including the unchanged meta import of
`Silver.CertificateWitness`, and use only the corresponding small certificates plus
the unchanged profile certificate. They do not import the large output
certificate.

The native focused gates released all eight CPUs before these runs. The source
lead verified no active managed reservation, all six native files against the
native sibling's exact snapshot, all eleven reviewed proof hashes, and the
primary source/proof closure before starting. Linux x86-64 detected eight CPUs
with affinity 0–7 and about 59.5 GiB of available memory. Native work remained
idle throughout this short validation window.

| Managed run | Result |
| --- | --- |
| [20261128T173545-012765562c2a](20261128T173545-012765562c2a/input-recheck.json) | Existing complete certificate-parity test passed for all 44 candidates in 5.200 seconds; 9.396 seconds including runner. All 1,989 captured inputs matched at retention. |
| [20261128T173622-d7f12d525ca7](20261128T173622-d7f12d525ca7/input-recheck.json) | All three complete equation targets passed in 21.482 seconds, with a fresh audit of 5,298 declarations. All 1,773 source inputs and both tools matched before the next run. |
| [20261128T173720-f390f9940df0](20261128T173720-f390f9940df0/input-recheck.json) | All three complete actual-source bridges passed in 135.528 seconds, with a fresh audit of 18,570 declarations. All 1,773 source inputs and both tools matched at retention. |

Each run used eight automatically allocated workers and full affinity 0–7.
Both Lean batches used eight automatically allocated threads per process and
16384 MiB per-process thresholds. These are native Linux incremental checks
with fresh scoped audits, not independent kernel replays. Both audits reported
only the allowed foundations `propext`, `Classical.choice` and `Quot.sound`.
The canonical events, logs, evidence and input rechecks are retained in the
linked packets. The terminal registry had no active run and zero reserved
workers at 17:40 UTC, when the source lead returned the CPU share to the native
thread.

The [handoff comparison](handoff-comparison.json) checked 1,819 source, proof,
runner and configuration paths against primary `421c73cdae`. Only the six
native files from the two declared native commits and the eleven reviewed proof
inputs differ. All other compared paths match. Primary integration must carry
those native commits together with these corresponding proof changes.

The package-source batch and whole-project source/module/axiom/provenance
checkpoint remain required, as does the complete native audit. The lead owns
their sequencing and final input snapshot. For later dense Lean modules, select
process concurrency from measured headroom and retain the reason for any
reduction, using 16 GiB per heavy process and full CPU affinity. Preserve the
successful span gate and matching output certificates rather than repeating
them as separate targets. These focused successes do not establish complete
#416 assurance.

The [independent critical review](review.md) accepted the eleven exact proof
candidates and native source mapping without blockers. Its one nonblocking
import-inventory correction is reflected above. The source lead continues in the previously selected Astra Max
role; current live model/effort and agent time/token/cost were not independently
exposed. No live harness goal was present; CLI memory was not updated.
