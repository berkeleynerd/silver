# Protected component Boolean literal visibility for #509

Implementation `b220d38ec99b41851a4c855e94c5c9e0ec8f6585` repairs the
[protected component initializer rule](../../../protected-objects.md#source-and-elaboration)
on `4903f0738d6b9ebc187b647a667522f8ebd0468e`. The original recognizer could
accept `True : Boolean := False; Flag : Boolean := True;`. The second
initializer read the earlier component. A same-named exported Boolean
constant had the same effect. Both spellings matched the literal token
test even when their bindings differed.

## Scope and meaning

`Protected_Spec_At` passes `Hidden_Outer (Text, Inner)` to `Component_Literal`.
`Inner` still holds the state just before this declaration. The returned
object frame becomes the next iteration's input only after the declaration
passes. The guard uses the matching visibility flag and the complete
initializer span. The underlying object reader retains its own-name mask,
type, range and static-value checks. The signed Integer path is unchanged.

`componentLiteral_iff` characterizes the test for every input frame, text
and object. For the selected Boolean spelling it requires a clear inherited
mark, absence of a matching bare name in the current tables, and the exact
token extent. `accepted_component` establishes that fact for a successful
iteration. `LiteralInPrefix` follows the actual previous iterations from the
private part to each accepted cell, and the declaration and package
histories retain the witness.

The native declaration model passes that same input frame. The new source
check selects the unique header and complete executable body of
`Component_Literal`, using the same visibility and token choices as the
model. It also checks the changed call inside `Protected_Spec_At`.
The complete reviewed output body contains 124,820 tokens. The
[checks](checks.json) identify the changed source and proof files, generated
certificate inputs, tools and managed results.

## Linux x86-64 checks

The new reader test reproduced four false admissions on the prior executable.
The lead's managed build `20261212T222930-6c3ff9e5d153` and
[reader test run](reader-tests.log) `20261212T223056-ba72c0804e28` passed
all 11 tests on the repaired compiler. The 14 visibility cases cover both
mixed-case literals, earlier components and exports, Integer objects and
subtypes, later declarations, and the unaffected opposite spelling. A separate
comparison matched all 143 Ada files and the test file to the implementation.

The lead ran the [focused native checks](native-checks.json) with the canonical
solver policy, one worker on CPU 4 and a 16 MiB stack. The three selectors
share the same 2,724 captured native inputs. All 156 repository inputs in
that inventory match this checkout. The retained reports identify the
complete selected entity in each run, with all 62 flow and proof checks
discharged.

| Native selector | Managed run | Flow | Proof |
| --- | --- | ---: | ---: |
| `Hidden_Outer` at line 8629 | `20261212T223649-d73b8267a1c9` | 2 | 9 |
| `Component_Literal` at line 10555 | `20261212T223831-08643940f68f` | 2 | 7 |
| `Protected_Spec_At` at line 10573 | `20261212T224018-1c5af93bdb65` | 7 | 35 |

The [model and candidate check](model.log) `20261212T223039-fa1beebb6093`
passed on the first attempt. It covered the complete inner declaration
procedure and its two loops, the component and package histories, the
initial-value proof and the revised source candidate. The fresh audit
checked 125,588 declarations across 1,690 modules. Build and audit took
193.827 s and 10.624 s respectively.

The [original-source check](source.log) `20261212T223544-36c99e50c0a1`
passed on the first attempt. `OutputBodyCertificate` reconstructs the full
Ada body at SHA-256
`5d0469fbac3f81cae938ca5a7f26e9af1191413d56fc538b0561e283d1a71336`.
`OutputSourceBridge` checks the complete reviewed shape against that
tokenization. The focused run also checked the source of `Hidden_Outer`,
`Hidden_Word` and `Function_Hides`, the visibility equations, and the
original declaration and package specification through
`ProtectedPackageAdmissionActual`. It included the package initial values
and the reached Main history. Build time was 4,124.676 s and the fresh
audit took 9.241 s for 225,321 declarations across 1,986 modules.
Both audits used only `propext`, `Classical.choice` and `Quot.sound`.
The managed source receipt retains hashes for 2,849 workspace inputs and
15,044 artifacts. The linked checks record the receipt and log digests.

The Lean checks use pinned 4.34.1 with two Lake workers, two Lean process
threads, 12,288 MiB per process and affinity restricted to CPUs 6 and 7.
Both captured source inventories match all 2,959 inputs at the implementation
commit. The incremental workspace was seeded from the idle audited run
`20261212T143052-a976c2a378dd` before editing. Generated output-body line
modules 3, 4 and 5 matched the seed. Modules 0, 1, 2, 6 and 7 changed, as
did the whole-file certificate.

The requested model and effort for source correspondence were GPT-6.3
Astra Max. Independent runtime model, effort, token and cost telemetry were
unavailable. This is focused evidence. Full integrated assurance and
independent delivery review remain with the lead. Independent kernel replay
was outside the scope of these checks.
