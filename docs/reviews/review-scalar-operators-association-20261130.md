# Scalar operator association: independent design review

The independent Astra Max reviewer approved checked left association under the
existing pinned GNAT/SPARK premise, without an Oracle amendment. The review
inspected main `91bc7c0074`, capability plan `3b3c758f30`, pinned producer sources
and retained experimental records. It completed by 2026-11-30 14:44 UTC and ran
no builds, tests or proofs. Selected settings were Astra Max; independent runtime
telemetry, precise elapsed time and token/cost data were unavailable.

The [verbatim original](review-scalar-operators-association-20261130.original.md.gz)
is retained unchanged, including its original scratch-relative references.
The durable [evidence packet](../evidence/scalar-expression-calls-444-20261130/README.md)
contains the cited producer inputs, native/SARIF reports and managed logs. The
fixed semantics references are Ada 2022 RM 4.5 and the pinned SPARK language
reference's operator-evaluation and user guide portability sections. Historical
compiler-only acceptance remains distinct from this application extension.

## Implementing response

- Accepted: each arithmetic intermediate is checked in textual left association;
  ordinary operand evaluation order stays unspecified. Only Main's own
  `main.adb` and the selected package's own body filename qualify for this
  advisory. It supplies no safety, initialization or termination evidence.
- Accepted: preserve the native policy's field/identity checks and Python's exact
  producer-record and SARIF multiset checks. This does not claim identical
  behavior for every fabricated JSON representation. Package Image/array
  advisories remain excluded. The pinned producer, unchanged snapshots, fixed
  switches and admitted-source pragma restriction are existing premises.
- Accepted: the first probes establish diagnostic shape on their experimental
  inputs. They use configuration pragmas outside Silver's grammar and generated
  no overflow-check records. Original Silver-source admission, proof/build/run,
  overflow checks and universal correspondence are still required.
- Implemented controls: test `A + B + C` where A is `-2 .. -1`, B is
  `2147483646 .. 2147483647` and C is `0 .. 1`; accept the safe left fold and
  reject `A + (B + C)` and `B + C + A`. Distinguish signed `mod`, unary negation
  after division, the Integer minimum and checked absolute value.

This is a policy/design review, not final review of the implementation or a
merge verdict. The subsequent parser implementation review and canonical
validation are separate #461 work. In particular, the later source-limit
parentheses test found stack exhaustion in candidate `94a5724dd6`; that repair
remains part of delivery and is not waived by this approval.
