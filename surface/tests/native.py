"""Observe the real Surface frontend from the Python integration suite.

Files, source overrides and provider projections go through the same native request
interface as the editor. Test expectations stay in their owning fixtures.
"""
from pathlib import Path

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request


class Provider:
    """The supplied declaration projection and its explicit admission options."""

    def __init__(self, path, interface, output_directory=None, **options):
        fields = {
            'experimental_word_outcomes': 'experimentalWordOutcomes',
            'experimental_byte_views': 'experimentalByteViews',
            'source_byte_bindings': 'sourceByteBindings',
            'source_span_bindings': 'sourceSpanBindings',
            'source_host_bindings': 'sourceHostBindings',
        }
        translated = {fields[name]: value for name, value in options.items()}
        if output_directory is not None:
            translated['outputDirectory'] = str(output_directory)
        self.entry = Path(path).resolve()
        self.interface = interface
        self.options = translated

    @classmethod
    def for_source(cls, path, interface, output_directory=None):
        return cls(path, interface, output_directory, experimental_word_outcomes=True,
                   source_byte_bindings=True, source_span_bindings=True,
                   source_host_bindings=True)


class Program:
    def __init__(self, fields):
        self.fields = fields
        self.observation = request('inspect', **fields)

    def api(self, entry=None):
        if entry is None:
            return self.observation['api']
        return request('api', **self.fields, entry=entry)

    @property
    def functions(self):
        return self.observation['functions']

    def generate(self, operation, **parameters):
        report = request(operation, **self.fields, **parameters)
        return report['core'], report['mappings']


def parse(source, *, path='<source>'):
    return request('parse', path=str(path), source=source)


def declarations(source):
    return {d['name']['text']: d for d in parse(source)['declarations']}


def return_fact(program, entry):
    """Join the checker’s facts to the returned expression in its parsed source."""
    syntax = request('parse', **program.fields)
    fn = next(d for d in syntax['declarations'] if d['name']['text'] == entry)
    stmt, = fn['body']['statements']
    site = stmt['value']['site']
    report = request('inspect', **program.fields, observations=True)
    return next(fact for fact in report['functions'][entry]['expressions']
                if (fact['line'], fact['column']) == (site['line'], site['column']))


def _program(path, source, library, source_profile, features):
    fields = {'path': str(path), 'profile': source_profile}
    if source is not None:
        fields['source'] = source
    if library is not None:
        fields.update(provider=str(library.entry), providerInterface=library.interface,
                      providerOptions=library.options)
    if features:
        fields['features'] = features
    return Program(fields)


def check(source, library=None, *, source_profile='control', **features):
    return _program('<source>', source, library, source_profile, features)


def load(path, library=None, *, source=None, source_profile='readonly-bytes', **features):
    return _program(Path(path).resolve(), source, library, source_profile, features)


def export(program, entry, *, calls='inline', export_name=None, **options):
    fields = {'entry': entry, 'calls': calls}
    if export_name is not None:
        fields['exportName'] = export_name
    if options:
        fields['storage'] = options
    return program.generate('emit-core-export', **fields)


def auto_export(program, entry, *, export_name=None):
    fields = dict(program.fields, entry=entry, calls='auto')
    if export_name is not None:
        fields['exportName'] = export_name
    result = request('emit-core-export', **fields)
    return result['core'], result['mappings'], result['call_selection']


def bind_inputs(program, entry, inputs):
    return program.generate('emit-core', entry=entry, inputs=encode(list(inputs)))


def compile_source(source, entry, inputs):
    program = check(source)
    core, mapping = bind_inputs(program, entry, inputs)
    return core, mapping, program.api()
