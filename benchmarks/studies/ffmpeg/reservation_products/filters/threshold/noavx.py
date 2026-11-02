"""Check all original threshold frames under the recorded Nehalem CPUID."""
import json
import subprocess
import sys


def main():
    mode, qemu, cpuid, program = sys.argv[1:]
    run = [qemu, '-cpu', 'Nehalem']
    if subprocess.check_output([*run, cpuid]) != b'0 0\n':
        raise ValueError('the selected guest exposes AVX or AVX2')
    fields = []
    for width,height in ((31,17),(320,180)):
        for fmt in ('gray','gray16le'):
            for held,negative in ((0,0),(1,5)):
                result = subprocess.run([*run, program, fmt, str(width), str(height), str(negative), str(held), 'native'],
                                        stdout=subprocess.PIPE, check=True)
                expected = width*height*(2 if fmt=='gray16le' else 1)
                if len(result.stdout) != expected:
                    raise ValueError(f'partial {fmt} guest frame')
                fields.append(result.stdout)
    if mode == 'proof':
        sys.stdout.buffer.write(b''.join(fields))
    else:
        print(json.dumps({'cpuid_avx':0,'cpuid_avx2':0,'complete_shapes':len(fields),
                          'complete_output_bytes':sum(map(len,fields))}))


if __name__=='__main__':main()
