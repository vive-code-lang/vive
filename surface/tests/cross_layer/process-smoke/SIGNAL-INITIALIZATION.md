# Explicit SIGCHLD initialization — source/data addendum, unrun

The helper's getsignal check is insufficient to establish that SA_NOCLDWAIT is
clear. Linux documents three conditions for an exited child to retain its PID:
SIGCHLD must not be explicitly ignored, SA_NOCLDWAIT must not be set (even with
SIG_DFL), and no other code may reap the zombie. The smoke adopts these ambient
conditions; it does not use pidfd_open. [Linux pidfd_open NOTES](https://man7.org/linux/man-pages/man2/pidfd_open.2.html#NOTES)

Before any smoke thread or Popen, the OWNED standalone runner's main thread must
explicitly call signal.signal(SIGCHLD, SIG_DFL), even if getsignal reports default.
A raised error aborts before launch. No handler/background reaper, external wait
or later SIGCHLD action mutation is permitted. Root-selected subreaper36/37 and
the existing main-only non-reaping witnesses remain separate; neither may reap
the helper's leader. Adopted descendants are waited only after helper completion.

Independently reviewed exact CPythonv3.12.7: signal_signal_impl selects SIG_DFL
for the default-handler value and subsequently calls PyOS_setsig; there is no
shortcut for an already-default handler. Its pending-signal check can fail first,
which is an initialization failure, not a successful reset. [signalmodule.c478–500](https://github.com/python/cpython/blob/v3.12.7/Modules/signalmodule.c#L478-L500)

With HAVE_SIGACTION, PyOS_setsig builds a replacement action with the supplied
handler, an empty mask and SA_ONSTACK flags before sigaction. It does not request
SA_NOCLDWAIT. Thus the selected reset is supported by this source path rather
than an assumed inspection of a C struct. [pylifecycle.c2940–2956](https://github.com/python/cpython/blob/v3.12.7/Python/pylifecycle.c#L2940-L2956)

getsignal reads CPython's cached handler and does not inspect sigaction flags.
[signalmodule.c525–536](https://github.com/python/cpython/blob/v3.12.7/Modules/signalmodule.c#L525-L536)
Trust that the selected installed CPython implements the reviewed Linux
HAVE_SIGACTION branch and that libc/kernel honor it. A version string or file
fingerprint alone proves no build-to-source or kernel-state correspondence.
Root binds its interpreter/runtime explicitly; a different implementation needs
review. Do not guess struct sigaction layout with ctypes or claim runtime ABI
flag inspection. No signal reset or prctl has actually run for this packet.

Helperac4, child bytes, manual streams, deadlines and six-case/count literals are
unchanged. initial-PLAN.md retains the earlier plan; this is its explicit data
amendment before Root's maintained freeze. Initializer/witness/smoke driver remain
unimplemented here. Issue325's portable lifecycle fix and real OS qualification
remain open. Future authored promotion uses Conventional Commits.
