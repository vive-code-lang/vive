"""Bounded private lexical units; generated code still requires Core admission."""
from .model import Token, fail
from .checking import Checked
from .operation_lexical_source import elaborate


def has_lexical(module):
    return any(fn.lexical is not None for fn in module.functions.values())


class LexicalBodies(Checked):
    def __init__(self, module, library, *, experimental=False):
        fn = next(fn for fn in module.functions.values() if fn.lexical is not None)
        if (module.imports or module.domains or module.parser.sums or module.parser.resources
                or len(module.functions) != 1 or fn.public):
            fail('S_BODY_SCOPE', 'one private lexical body requires a standalone module without imports or local types', fn.token)
        if library is None:
            fail('S_LIBRARY', 'private lexical bodies require a checked --core-library provider', fn.token)
        body = elaborate(fn.lexical, library)
        self.source, self.module = module.text, module.name
        self.library, self.functions = library, module.functions
        self.domains, self.sums, self.resources, self.externals = {}, {}, {}, {}
        self.api_resource_names = set()
        self.calls = {fn.name: set()}
        self.operation_body_units = {fn.name: body}
        self.operation_unit_names = (fn.name,)
        self.operation_experimental = experimental
        self.operation_profile = ('experimental-private-lexical-continuation' if experimental
                                  else 'private-lexical-operation-continuation')

    def operation_contract(self, name):
        contract = self.operation_body_units[name].contract()
        if not self.operation_experimental:
            contract.pop('experimental')
            contract['source_form'] = 'lexical continuation'
            contract['limits'] = ('One private standalone unit; no stored outcome, provider-behavior freshness or host grant.')
        return dict(contract, admission=self.operation_profile,
                    cleanup='no synthesized trap, cancellation, wait or finalizer')

    def emit_unit(self, name):
        body = self.operation_body_units.get(name)
        if body is None: fail('S_OPERATION', 'select the private lexical body', Token(name, 1, 1))
        return body.emit()
