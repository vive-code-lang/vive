"""Bounded standalone private operation bodies; Core admission remains required."""
from .model import Token, fail
from .checking import Checked
from .operation_bodies import elaborate


def has_bodies(module):
    return any(fn.forwarding is not None and fn.forwarding.branches is not None
               for fn in module.functions.values())


class OperationBodies(Checked):
    def __init__(self, module, library, *, experimental_nested=False):
        fn = next(fn for fn in module.functions.values()
                  if fn.forwarding is not None and fn.forwarding.branches is not None)
        if (module.imports or module.domains or module.parser.sums or module.parser.resources
                or len(module.functions) != 1 or fn.public):
            fail('S_BODY_SCOPE', 'one private operation body requires a standalone module without imports or local types', fn.token)
        if library is None:
            fail('S_LIBRARY', 'private operation bodies require a checked --core-library provider', fn.token)
        declaration = fn.forwarding
        literals = {formal.text: value.value for formal, value in declaration.bindings}
        nested = declaration.branches.has_nested
        # Keep explicitly selected research profiles identifiable in old receivers.
        # The normal loader uses the same checked tree without that research label.
        self.operation_experimental = nested and experimental_nested
        if nested:
            from .operation_source import elaborate as elaborate_tree, from_branches
            body = elaborate_tree(from_branches(module.name, fn.token, declaration.target,
                                               literals, declaration.branches), library)
        else:
            body = elaborate(module.name, fn.token, declaration.target,
                             literals, declaration.branches, library)
        self.source, self.module = module.text, module.name
        self.library, self.functions = library, module.functions
        self.domains, self.sums, self.resources, self.externals = {}, {}, {}, {}
        self.api_resource_names = set()
        self.calls = {fn.name: set()}
        self.operation_body_units = {fn.name: body}
        self.operation_unit_names = (fn.name,)
        self.operation_profile = ('experimental-private-nested-continuation' if self.operation_experimental
                                  else 'private-nested-operation-continuation' if nested
                                  else 'private-operation-continuation')

    def operation_contract(self, name):
        contract = self.operation_body_units[name].contract()
        if not self.operation_experimental:
            contract.pop('experimental')
            contract['source_form'] = 'continuation'
        contract['admission'] = self.operation_profile
        contract['cleanup'] = 'no synthesized trap, cancellation, wait or finalizer'
        return contract

    def emit_unit(self, name):
        body = self.operation_body_units.get(name)
        if body is None:
            fail('S_OPERATION', 'select the private operation body', Token(name, 1, 1))
        return body.emit()
