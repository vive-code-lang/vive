"""Generate only the native observer ABI dimensions, never expected values."""
from pathlib import Path

TEMPLATE = Path(__file__).with_name("argument_observer.c.in").read_text()


def render(inputs, outputs):
    if type(inputs) is not int or not 0 <= inputs <= 64:
        raise ValueError('observer input dimension must be0..64')
    if type(outputs) is not int or not 1 <= outputs <= 4:
        raise ValueError('observer output dimension must be1..4')
    parameters = ['uint64_t']*inputs + ['uint64_t *']*outputs
    signature = '#define INPUTS '+str(inputs)+'\n#define OUTPUTS '+str(outputs)+'\n'
    signature += 'extern bool vive_arguments('+', '.join(parameters)+');'
    actuals = [f'input[{i}]' for i in range(inputs)] + [f'&out[{i}]' for i in range(outputs)]
    return TEMPLATE.replace('__SIGNATURE__', signature).replace('__ACTUALS__', ', '.join(actuals))
