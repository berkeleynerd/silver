# Protected scalar objects and Singleton

[Stage #515](https://github.com/berkeleynerd/silver/issues/515) tracks one
candidate mapping for [feature #417](https://github.com/berkeleynerd/silver/issues/417).

## Initial assessment and sample run — 2026-12-11

The captured task requires access to non-static members of a global singleton to
operate on the same instance. The initial progression used a private record and
package-level instance. The current sample declares one library-level
protected object with one initialized private Integer. Main reads its initial
value directly, sets it to 42 through a package wrapper and reads it through
another wrapper.
Main then sets the same object directly to the minimum Integer and reads it
back. The three printed values are 0, 42 and −2147483648. The captured Ada
examples include a protected-object implementation. [Task](s/singleton/task.wiki) ·
[Ada implementation](s/singleton/ada-4.ada) ·
[Sample](../samples/rosetta_singleton) · [Delivery test](../tests/test_protected_objects.py)

The original three units match the 1,317-byte Singleton case in the Linux
producer packet. The integrated Silver compiler at `909cd48f25` admitted,
proved, built and bound the same units in managed run
`20261211T053011-9885859372d3`. The Singleton test compared each source
snapshot and the Ravenscar configuration byte for byte and checked all three
output lines. In the same run the separate mailbox test failed during report
auditing. Stage #515 remains open through feature assurance and review.
[Producer evidence](../docs/evidence/protected-objects-508-20261211/README.md) ·
[Integrated test results](https://github.com/berkeleynerd/silver/issues/511#issuecomment-7611092031)

Five captured candidate assessments list `tasking` in their surface. Atomic
updates requires concurrent transfer workers and observation of their totals.
Checkpoint synchronization coordinates workers at checkpoints. Concurrent
computing and Parallel calculations require concurrent execution. Mutex requires acquiring
and releasing an explicitly managed lock. Multiton, a neighboring pattern,
requires instances selected by a key. Each falls outside a single protected
object called from the environment task. [Atomic updates](a/atomic-updates/task.wiki) ·
[Checkpoint synchronization](c/checkpoint-synchronization/task.wiki) ·
[Concurrent computing](c/concurrent-computing/task.wiki) ·
[Parallel calculations](p/parallel-calculations/task.wiki) ·
[Mutex](m/mutex/task.wiki) · [Multiton](m/multiton/task.wiki)

## Staged assessment — 2026-12-12

The protected declaration creates one instance of its anonymous type. The
instance's private Integer is initialized to zero. The package's `Store` and
`Snapshot` procedures call the same protected `Set` and `Get` operations that
Main calls directly. The getter supplies a whole assignment to a scalar
before Main prints the snapshot. The assessment records the precise
`library-level-protected-objects` construct. Its support declaration remains
pending #511's feature assurance and independent acceptance. [Selected grammar](../docs/protected-objects.md) ·
[Delivery checkpoint #511](https://github.com/berkeleynerd/silver/issues/511)

The mailbox-audit repair rerun at `35c9ba8d39` passed all four protected-object
tests on Linux in managed run `20261211T053725-ab003b703082`. The Singleton test
checked and compiled the same three author units, compared the retained source
and configuration bytes, and ran the executable. It required stdout
`" 0\n 42\n-2147483648\n"`, empty stderr and status zero. [Managed rerun](https://github.com/berkeleynerd/silver/issues/511#issuecomment-7611196901) ·
[Test source](../tests/test_protected_objects.py)

The targeted source review used the launch selection GPT-6.2 Sol at Extra
High effort. Live runtime model and effort were unavailable for independent
verification.

Alongside the five candidate assessments above, the remaining nine assessments
with a `tasking` tag also require facilities beyond the protected singleton.

| Captured task | Required behavior |
| --- | --- |
| [Active object](a/active-object/task.wiki) | The integrator updates concurrently against a clock. |
| [Chat server](c/chat-server/task.wiki) | Several clients exchange messages over sockets. |
| [Dining philosophers](d/dining-philosophers/task.wiki) | Five concurrent philosophers wait for and release shared forks. |
| [Events](e/events/task.wiki) | One task waits for a signal from another after a delay. |
| [Handle a signal](h/handle-a-signal/task.wiki) | An asynchronous operating-system signal reaches a handler. |
| [Metered concurrency](m/metered-concurrency/task.wiki) | Several workers acquire and release a counting semaphore around timed work. |
| [Rendezvous](r/rendezvous/task.wiki) | A task accepts synchronous printer requests and reports the specified error to callers. |
| [Sorting algorithms/Sleep sort](s/sorting-algorithms/sleep-sort/task.wiki) | Independent tasks delay according to their input values and emit results in wake order. |
| [Synchronous concurrency](s/synchronous-concurrency/task.wiki) | Two concurrent units exchange file lines and a count before both terminate. |

The one-object grammar also leaves the captured Szymański's algorithm draft
pending parallel workers and bounded waiting. Call an object method requires a
class or static method and an instance method of the same class. An ordinary
package wrapper still calls the singleton's instance operation, so it supplies
only that side of the example. The protected mailbox serves as a composition
sample for scalar state. Queue/Definition already has an assessed FIFO solution
with its required empty-pop behavior. Singleton is the only new faithful
mapping identified for this fragment. [Szymański's algorithm](s/szymanskis-algorithm/task.wiki) ·
[Call an object method](c/call-an-object-method/task.wiki) ·
[Queue/Definition](q/queue/definition/silver.md)
