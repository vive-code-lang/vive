"""Compare real PocketSphinx utterances, PCM and timed metadata in two FFmpeg builds."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


PHRASE = 'go forward ten meters'
OFFSET = 997


def run(exe, audio, packet, options, work, channels=1, auto=True, rate=16000):
    metadata = work / 'events'
    metadata.unlink(missing_ok=True)
    graph = [f'asetnsamples=n={packet}:p=0', f'asetpts=PTS+{OFFSET}',
             'asr' + ('=' + options if options else ''),
             f'ametadata=mode=print:key=lavfi.asr.text:file={metadata}']
    raw = work / 'speech.pcm'
    raw.write_bytes(audio)
    args = [exe, '-hide_banner', '-nostdin', '-v', 'error', '-f', 's16le', '-ar', str(rate),
            '-ac', str(channels), '-i', raw]
    if not auto:
        args.append('-noauto_conversion_filters')
    proc = subprocess.run([*args, '-af', ','.join(graph), '-c:a', 'pcm_s16le', '-f', 's16le', 'pipe:1'],
                          capture_output=True)
    return proc, metadata.read_text() if metadata.exists() else ''


def events(text, packet):
    result = []
    lines = text.splitlines()
    for stamp, entry in zip(lines[::2], lines[1::2], strict=True):
        m = re.fullmatch(r'frame:(\d+)\s+pts:(\d+)\s+pts_time:([\d.]+)', stamp.strip())
        if not m or not entry.startswith('lavfi.asr.text='):
            raise ValueError(f'Unexpected timed metadata {stamp!r} / {entry!r}')
        frame, pts = map(int, m.groups()[:2])
        if pts != OFFSET + frame * packet or abs(float(m[3]) - pts / 16000) > 0.00001:
            raise ValueError(f'Invalid timestamp for frame {frame}, PTS {pts}')
        result.append((pts, entry.split('=', 1)[1]))
    return result


def check(stock, candidate, source, work, default_model):
    model = source / 'model/en-us'
    speech = (source / 'test/data/goforward.raw').read_bytes()
    silence = bytes(16000 * 2)
    lm = model / 'en-us.lm.bin'
    inputs = f'hmm={model}/en-us:dict={model}/cmudict-en-us.dict'
    language = f'{inputs}:lm={lm}'
    control = work / 'language-models'
    control.write_text(f'{lm} english\n')
    named = f'{inputs}:lmctl={control}:lmname=english'
    cases = [('speech', speech + silence, 317, language, 1),
             ('restart', speech + silence + speech + silence, 643, language, 2),
             ('named model', speech + silence, 997, named, 1),
             ('silence', 2 * silence, 271, language, 0),
             ('open utterance at EOF', speech[:32000], 157, language, 0)]
    if default_model:
        cases.append(('installed defaults', speech + silence, 317, '', 1))
    for name, audio, packet, options, count in cases:
        expected = None
        for exe in (stock, candidate):
            log = work / 'decoder.log'
            log.unlink(missing_ok=True)
            settings = (options + f':logfn={log}') if options else ''
            proc, metadata = run(exe, audio, packet, settings, work)
            if proc.returncode or proc.stdout != audio:
                raise AssertionError(f'{name} failed on {exe}, exit {proc.returncode}: {proc.stderr.decode()}')
            if options and (not log.exists() or not log.stat().st_size):
                raise AssertionError(f'{name} did not write the PocketSphinx log')
            decoded = events(metadata, packet)
            if [phrase for _, phrase in decoded] != [PHRASE] * count:
                raise AssertionError(f'{name} returned {decoded!r}')
            if expected is not None and metadata != expected:
                raise AssertionError(f'{name} changed frame metadata: {expected!r} -> {metadata!r}')
            expected = metadata
        print(f'{name}: {len(audio)//2} unchanged samples; {decoded}')
    # This model's FFT admits the 18 kHz acoustic frame and refuses the
    # wider frame at 22.05 kHz.
    for rate in (18000, 22050):
        audio = bytes(rate * 2)
        codes = []
        for exe in (stock, candidate):
            log = work / 'rate.log'
            log.unlink(missing_ok=True)
            proc, meta = run(exe, audio, 317, f'{language}:rate={rate}:logfn={log}', work, auto=False, rate=rate)
            setting = next(line for line in log.read_text().splitlines() if line.startswith('-samprate\t'))
            if float(setting.split()[-1]) != rate or meta:
                raise AssertionError(f'{rate} Hz: wrong SDK setting or speech on silence')
            if rate == 18000 and (proc.returncode or proc.stdout != audio):
                raise AssertionError(f'{rate} Hz failed with {proc.returncode}')
            if rate == 22050 and (proc.returncode <= 0 or proc.stdout):
                raise AssertionError(f'{rate} Hz did not report the model refusal')
            codes.append(proc.returncode)
        if codes[0] != codes[1]:
            raise AssertionError(f'{rate} Hz changed the model refusal: {codes}')
        print(f'{rate} Hz: SDK received the requested rate, exit {codes[0]}')

    missing = work / 'missing-model'
    refusals = [('acoustic model', f'hmm={missing}', 1, True), ('dictionary', f'dict={missing}', 1, True),
                ('unnamed language set', f'{inputs}:lmctl={control}', 1, True),
                ('stereo without conversion', language, 2, False)]
    for name, options, channels, auto in refusals:
        replies = [run(exe, silence, 317, options, work, channels, auto) for exe in (stock, candidate)]
        rc = replies[0][0].returncode
        if rc <= 0 or any(proc.returncode != rc or proc.stdout or meta for proc, meta in replies):
            raise AssertionError(f'{name} did not give the same clean refusal: {[p.returncode for p, _ in replies]}')
        print(f'{name}: refused with exit {rc}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path)
    parser.add_argument('candidate', type=Path)
    parser.add_argument('source', type=Path, help='PocketSphinx 5prealpha source with its English model and goforward.raw')
    parser.add_argument('--default-model', action='store_true', help='also use the installed SDK default English model')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        check(args.stock.resolve(), args.candidate.resolve(), args.source.resolve(), Path(temp), args.default_model)
