"""Select the original Smacker films needed by a registered workload."""
from pathlib import Path

from reservation_products.counter_build import fate_file

FILMS = {'wetlogo': 'wetlogo.smk', 'stereo': '20130402_vc-error_sound-clicks.smk', 'example': 'example.smk'}


def films(products, names, requested):
    root = Path(products.inputs.get('smacker', Path(products.inputs.get('fate', products.cache/'media/fate'))/'smacker'))
    for name in names:
        if requested and not any(job.startswith(name+'-') for job in requested):
            continue
        path = Path(products.inputs.get(name, root/FILMS[name]))
        if not path.is_file():
            if name == 'wetlogo' and name not in products.inputs:
                path = fate_file(products, 'smacker/'+FILMS[name])
            else:
                raise FileNotFoundError(f'Pass --input {name}=/path/to/{FILMS[name]} or --input smacker=/path/to/the/films')
        yield name, path
