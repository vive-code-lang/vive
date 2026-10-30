"""Read checked table images for native static initializers."""
import subprocess


def checked_tables(native, source):
    output = subprocess.check_output([native, 'tables', source], text=True)
    for line in output.splitlines():
        name, width, *values = line.split('\t')
        yield name, int(width), list(map(int, values))


def c_string(data):
    spelling = ''.join(chr(byte) if 32 <= byte < 127 and chr(byte) not in '\"\\'
                       else f'\\{byte:03o}' for byte in data)
    return '"' + spelling + '"'
