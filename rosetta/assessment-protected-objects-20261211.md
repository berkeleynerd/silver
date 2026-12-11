# Protected scalar objects and Singleton

[Stage #515](https://github.com/berkeleynerd/silver/issues/515) tracks one
candidate mapping for [feature #417](https://github.com/berkeleynerd/silver/issues/417).
The existing coverage record and progression retain their delivery status
while the compiler and its proofs are under development.

The captured task requires all operations on a global singleton to use the
same instance. The sample declares one library-level protected object, with
one initialized private Integer. Main reads its initial value directly, sets
it to 42 through a package wrapper and reads it through another wrapper.
Main then sets the same object directly to the minimum Integer and reads it
back. The three printed values are 0, 42 and −2147483648. The captured Ada
examples include a protected-object implementation. [Task](s/singleton/task.wiki) ·
[Ada implementation](s/singleton/ada-4.ada) ·
[Sample](../samples/rosetta_singleton) · [Delivery test](../tests/test_protected_objects.py)

The three original sample units match the 1,317-byte Singleton case in the
Linux producer packet. It proved, built, bound and ran under the selected
configuration. The delivery test exercises the public Silver compiler,
checks the original unit snapshots and configuration, then compares the
executable's output byte for byte. Its result on the integrated compiler
and the universal assurance belong in the delivery record. [Producer evidence](../docs/evidence/protected-objects-508-20261211/README.md)

The five captured assessments tagged `tasking` still require additional
facilities. Atomic updates requires three concurrent workers. Checkpoint
synchronization coordinates workers at checkpoints. Concurrent computing and
Parallel calculations require concurrent execution. Mutex requires acquiring
and releasing an explicitly managed lock. Multiton, a neighboring pattern,
requires instances selected by a key. Each falls outside a single protected
object called from the environment task. [Atomic updates](a/atomic-updates/task.wiki) ·
[Checkpoint synchronization](c/checkpoint-synchronization/task.wiki) ·
[Concurrent computing](c/concurrent-computing/task.wiki) ·
[Parallel calculations](p/parallel-calculations/task.wiki) ·
[Mutex](m/mutex/task.wiki) · [Multiton](m/multiton/task.wiki)
