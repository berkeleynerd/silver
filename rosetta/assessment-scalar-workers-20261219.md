# Scalar worker computation and Rosetta, 2026-12-19

The [scalar worker sample](../samples/scalar_worker/) demonstrates
`scalar-worker-computation`, catalogue `scalar_worker_computation`. A
feeder repeatedly offers an Integer to one protected object. A second
task receives an Integer through the Boolean-guarded entry, decodes it
in an ordinary package function and calls a separate protected procedure
to claim a key. The two tasks can appear in either order, with bodies in
declaration order. The three original units include a null Main. The
worker loop has a fixed sequence of three steps and runs without
application I/O or timing operations.
[Delivery plan](../docs/scalar-workers.md) ·
[Linux delivery evidence](../docs/evidence/scalar-workers-619-20261218/delivery/README.md) ·
[Validation and review issue #620](https://github.com/berkeleynerd/silver/issues/620)

A caller may wait indefinitely. After entry service, the Integer is
copied back into the receiving task's private local. Its computation
runs outside its protected action. Publication acts on the current state
under a fresh lock. For example, if the worker takes 101 and the feeder
offers 102 before publication, the worker uses 101 to compute player 1.
The claim leaves 102 pending for the next reception. The sample
illustrates this separation of caller data and shared state. The
[delivery plan](../docs/scalar-workers.md#delivery-plan) specifies the
required original-source and complete assurance checks.

## Active object

[Active object revision 413970](a/active-object/task.wiki) requires an
active integrator with callable `Input` and `Output` methods. It retains
the previous input and time measurements for trapezoid integration and
accumulates the integral. Its test selects a 0.5 Hz sine, waits two
seconds, sets the input to zero, waits another half second and checks
that the queried integral is approximately zero. The scalar worker
can compute privately and publish one Integer. The integrator still
needs time measurements for successive updates, the input and query
interfaces, and the timed test. The periodic form reads the clock once
at activation and waits on its own release schedule.
[Earlier periodic mailbox assessment](assessment-periodic-mailbox-20261218.md#other-tasking-assessments)

## Events

[Events revision 412774](e/events/task.wiki) requires an event that stays
signaled until explicitly reset and a demonstration that waits one
second before signaling a waiting task. The worker entry can wait on a
Boolean flag. In the sample, reception clears that flag. The additional
protected procedure runs as the worker publishes its result on every
iteration, so it supplies no independently callable reset. The scalar
worker has no timed release. The periodic mailbox can express a
one-second release, and its single-operation peers provide no
independent reset.
[Earlier periodic mailbox assessment](assessment-periodic-mailbox-20261218.md#events)

## Chat server

[Chat server revision 414107](c/chat-server/task.wiki) requires simultaneous
Telnet sessions whose users sign on with nicknames. It broadcasts each
message to the other connected users and sends arrival and departure
notifications. A receive, compute and publish cycle could serve as
one building block. The sample's single feeder is a synthetic source,
its worker receives one Integer at a time, and publication updates
protected state. The application still needs network I/O, management of
multiple sessions and text broadcasting. The archived Ada solution
takes the listening port on the command line. The task leaves port
selection open.
[Archived Ada solution](c/chat-server/ada-1.ada)

## Assessment result

The comparison used the captured task revisions, original sample units,
catalogue and admission code at `d719354c9a`. It found zero complete
Rosetta mappings. For the existing Rosetta inclusion policy, Active
object and Events still require unsupported uses of clock or delay, and
Chat server still requires network effects. The broader `tasking`
identifier remains outside the supported list.

The lead selected GPT-6.2 Sol at Extra High effort for this contributor
assessment. Live runtime settings, token count and cost were unavailable
for independent verification.
