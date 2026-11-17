# VP6 models, entropy and motion

The registered VP6, VP6F and VP6A decoders share these Surface procedures.
A key frame resets the probability models and coefficient order. Later
packets update those models before decoding six coefficient blocks per
macroblock. Range and Huffman streams each use their own symbol decoder and
share coefficient placement and AC dequantization.

Motion compensation chooses the reference and interpolation mode in Surface.
The four-tap filter clips the horizontal result before the vertical pass, as
VP6 requires. Both passes accept either frame stride direction. FFmpeg owns
the decoder context, range and VLC cursors, frame buffers and DSP tables.

Configure the pinned FFmpeg build with `--enable-libvive-vp6models`. Its
`libavcodec/vp6.o` imports the model, entropy and motion procedures.
`libavcodec/vp6dsp.o` installs the diagonal filter in the DSP table.

Run `make fate-vp6` from a configured FFmpeg build with the FATE samples.
The VP6 packet-history checker in [the parent directory](../check.py)
compares the registered decoders with stock FFmpeg across interlaced frames,
alpha, decoder flush and recovery. The EA `g36.vp6` sample exercises both
Huffman and range-coded coefficients.

The decoding algorithms and probability tables derive from Aurelien Jacobs'
FFmpeg VP6 decoder and DSP implementation and carry LGPL-2.1-or-later.
