"""Synthetic Git reads for receipt validators."""


def revision_reader(source, build, objects, *, prior=None):
    def read(*argv):
        if argv[:2] == ('rev-parse', '--verify'):
            revision = argv[2].removesuffix('^{commit}')
            if revision in (source, build):
                return revision + '\n'
        if argv == ('diff', build, source, '--', 'core'):
            return ''
        if argv[0] == 'rev-parse' and argv[1].startswith(source + ':'):
            return ''.join(objects[arg.removeprefix(source + ':')] + '\n' for arg in argv[1:])
        if prior is not None:
            return prior(*argv)
        raise ValueError('unexpected synthetic Git read: ' + repr(argv))

    return read
