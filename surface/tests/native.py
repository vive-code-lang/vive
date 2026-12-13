"""Observe the real Surface frontend from the Python integration suite.

Files, source overrides and providers go through the same native request
interface as the editor. Test expectations stay in their owning fixtures.
"""
from pathlib import Path

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request


class Provider:
    def __init__(self, path, interface=None, output_directory=None):
        self.entry = Path(path).resolve()
        self.interface = interface
        self.output_directory = output_directory


class Program:
    def __init__(self, fields):
        self.fields = fields
        self.observation = request('api', **fields)

    def api(self, entry=None):
        if entry is None:
            return self.observation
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


def _program(path, source, library):
    fields = {'path': str(path)}
    if source is not None:
        fields['source'] = source
    if library is not None:
        fields['providerFiles'] = [str(library.entry)]
        if library.output_directory is not None:
            fields['outputDir'] = str(library.output_directory)
    return Program(fields)


def check(source, library=None):
    return _program('<source>', source, library)


def load(path, library=None, *, source=None):
    return _program(Path(path).resolve(), source, library)


def export(program, entry, *, export_name=None):
    fields = {'entry': entry}
    if export_name is not None:
        fields['exportName'] = export_name
    return program.generate('emit-core-export', **fields)


def bind_inputs(program, entry, inputs):
    return program.generate('emit-core', entry=entry, inputs=encode(list(inputs)))
