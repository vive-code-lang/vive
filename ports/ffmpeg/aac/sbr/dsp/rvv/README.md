# RISC-V vector SBR

The RISC-V floating-point decoder selects autocorrelation when vector
binary32 arithmetic is available. Bit manipulation also enables QMF band
summation, energy, high-frequency prediction and gain filtering. The four
noise phases apply when the vector register is at most 32 bytes wide. The
band sum and gain filter use the existing checked arithmetic. [Selection
and high-band synthesis](highband.vive)

Prediction squares the bandwidth before scaling the lag-two coefficients,
then fuses each term into the current sample. The scalar multiply instruction
retains the coefficients' floating-point exceptions even for an empty interval.
Noise merges the harmonic into
its phase component. When no harmonic is present, the other component uses
one fused multiply-add and the phase component adds a rounded product. The
phase product still sets floating-point exception flags when a harmonic
replaces its value.

The energy and covariance kernels preserve the vector machine’s chosen strip
length and unordered reduction tree. Surface accumulates each floating-point
lane. Two small instruction regions query the actual strip length and fold
the finished lanes on that machine. [Reductions](reductions.vive)

The original FFmpeg 8.1.1 energy routine used the length of the final strip
to reduce sums from every strip. For an input containing two full strips and
two extra components, a single 1 in the first strip’s last lane could
therefore contribute zero. The accumulator and the corrected native
reference now reduce the first strip’s width, which includes every live
lane under either legal strip-selection policy. [Native correction](native-sum-square.patch)

The acceptance runner compares actual callback selection, full output
buffers, float PCM and the official FATE references. Its optional pristine
control records the original energy and FATE results separately. [Checks](tests/check.py)
