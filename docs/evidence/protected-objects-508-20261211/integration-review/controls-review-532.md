# Protected report controls and language review

An independent reviewer examined
[`8418b68bba`](https://github.com/berkeleynerd/silver/tree/8418b68bba8629237396ded536d3d87a80acafd6)
against `e6743ccba0` on December 14, 2026 for
[review #532](https://github.com/berkeleynerd/silver/issues/532).
The assignment selected GPT-6.3 Astra at Extra High effort. The live
settings, token count and cost were unavailable. The review took about
2 minutes 40 seconds on CPU 6 and used read-only inspection of source,
fixtures and retained evidence. It covered L10–L13, I4, I11 and I12.
The reviewer ran no tests, builds or proofs and did not audit Lean
internals or the complete compiler run.

**No blocking finding in scope.** The review checked the following evidence.

- The [fixture](../../protected-call-reports-511-20261211/) includes
  26 distinct retained blobs. Its new witness was captured using the
  earlier reader (source SHA-256 prefix `a03e45e1`) with 22 flow and 49 proof checks.
  Linux run `20261214T153239-4721ba296a2c` exercised the current
  reader, probe, independent Python auditor and controls. All 68 methods
  passed. The ten rejection families include locking rows, specification
  checksums, instance priority, call ownership and the Main work order.
  Both readers exercised the unreadable-file case without a skip.
  The named pipe control applies to the Python auditor alone.
- The [path records](utf8-roots-538.md) show the original rejection
  and successful quoted and unquoted absolute paths. Both readers still
  require phase agreement and reject NUL. Opaque high bytes apply to
  absolute dependency rows.
- Linux run `20261214T152505-b060b0e35d6e` passed the 14 methods for
  names and catalogue behavior. The [language rules](../../../../language.md#library-level-protected-scalar-object)
  give the object-level uniqueness condition. The shorter catalogue
  describes member restrictions and does not enumerate this condition.
  The review identified no contradictory permission. Keep the complete
  rule in the language document.
- The compiler owns the separate configuration pragmas. The author
  bytes remain the ones given to the proof and build commands.

The reviewer suggested making the direction of the call-set check
explicit in I12. A retained package call needs a corresponding source
edge. The producer can eliminate written calls. The disposition in the
[capability record](../../../protected-objects.md#response-to-the-december-14-review)
adopts this qualification.
