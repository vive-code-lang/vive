# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Recreate the four authored operands and both one-second FATE lavf_audio files."""
import struct
import subprocess


def sox(big, index, comment):
    channels, rate, frames = (2, 11025.5, 272) if index == 1 else (3, 48000, 16403)
    endian = '>' if big else '<'
    samples = [((n * 123793 + index * 91) % 2**32) - 2**31 for n in range(frames * channels)]
    padding = -len(comment) % 8
    extra = 8 * (index % 3)
    size = 28 + len(comment) + padding + extra
    prefix = (b'XoS.' if big else b'.SoX') + struct.pack(endian + 'IQdII', size, len(samples), rate,
                                                          channels, len(comment))
    return prefix + comment + bytes(padding + extra) + struct.pack(endian + str(len(samples)) + 'i', *samples)


def ircam(little, rate, channels, tag, payload):
    magic = bytes((0x64, 0xa3, 1, 0)) if little else bytes((0, 1, 0xa3, 0x64))
    return magic + struct.pack(('<' if little else '>') + 'fII', rate, channels, tag) + bytes(1008) + payload


def restore(root, sdk):
    root.mkdir(parents=True, exist_ok=True)
    (root / 'short-comment.sox').write_bytes(sox(True, 1, b'x'))
    (root / 'long-three-channel.sox').write_bytes(sox(False, 8, b'T' * 1025))
    floats = b''.join(struct.pack('>f', (n % 7 - 3) / 4) for n in range(259))
    (root / 'short-float.ircam').write_bytes(ircam(False, 8001, 1, 4, floats))
    stereo = b''.join(struct.pack('<h', (n * 7919 + 11) % 65536 - 32768) for n in range(2 * 16391))
    (root / 'long-stereo.ircam').write_bytes(ircam(True, 44100, 2, 2, stereo))
    # FFmpeg's FATE lavf_audio writes these two exact container files from tests/audiogen's raw signal.
    subprocess.run(['make', '-j1', 'tests/data/asynth1.sw'], cwd=sdk, check=True, stdout=subprocess.DEVNULL)
    for fmt in ('sox', 'ircam'):
        command = [sdk / 'ffmpeg', '-nostdin', '-v', 'error', '-y', '-auto_conversion_filters',
                   '-flags', '+bitexact', '-fflags', '+bitexact', '-threads', '1', '-ar', '44100',
                   '-f', 's16le', '-i', sdk / 'tests/data/asynth1.sw', '-flags', '+bitexact',
                   '-fflags', '+bitexact', '-threads', '1', '-metadata', 'title=lavftest', '-t', '1',
                   '-qscale', '10', '-f', fmt, root / ('fate-audiogen.' + fmt)]
        subprocess.run(command, check=True)
