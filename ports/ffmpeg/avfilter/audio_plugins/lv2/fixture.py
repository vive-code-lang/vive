"""Create a real LV2 bundle with deterministic audio, controls, atoms and URID probes."""
from pathlib import Path
import shlex
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
EFFECT = ("AUDIO_OUT", "GAIN", "ATOM_IN", "AUDIO_IN", "ATOM_OUT", "METER", "BIAS", "CV_OPTIONAL", "OPTIONAL")
PORTS = {
    "gain": EFFECT, "fixed": EFFECT, "bounded": EFFECT, "power": EFFECT,
    "stereo": ("AUDIO_OUT", "AUDIO_IN", "GAIN", "AUDIO_IN", "AUDIO_OUT", "BIAS"),
    "expand": ("AUDIO_OUT", "AUDIO_IN", "GAIN", "AUDIO_OUT"),
    "three": ("AUDIO_IN", "AUDIO_OUT", "AUDIO_OUT", "AUDIO_IN", "AUDIO_IN", "AUDIO_OUT"),
    "meter": ("AUDIO_IN", "METER"),
    "source": ("AUDIO_OUT", "GAIN", "AUDIO_OUT", "ATOM_IN", "ATOM_OUT", "BIAS"),
    "plain": ("AUDIO_OUT",),
    "optional": ("AUDIO_IN", "AUDIO_OUT", "OPTIONAL"),
    "invalid": ("AUDIO_OUT", "INVALID"), "fail": ("AUDIO_OUT",), "unsupported": ("AUDIO_OUT",),
}
TYPES = {"AUDIO_IN": "lv2:InputPort, lv2:AudioPort", "AUDIO_OUT": "lv2:OutputPort, lv2:AudioPort",
         "GAIN": "lv2:InputPort, lv2:ControlPort", "BIAS": "lv2:InputPort, lv2:ControlPort",
         "METER": "lv2:OutputPort, lv2:ControlPort", "ATOM_IN": "lv2:InputPort, atom:AtomPort",
         "ATOM_OUT": "lv2:OutputPort, atom:AtomPort", "CV_OPTIONAL": "lv2:InputPort, lv2:CVPort",
         "OPTIONAL": "<urn:vive:OtherPort>", "INVALID": "<urn:vive:OtherPort>"}
PREFIX = "urn:vive:lv2:"


def port(index, role):
    symbol = role.lower() if role in ("GAIN", "BIAS", "METER") else f"p{index}"
    values = [f"a {TYPES[role]}", f"lv2:index {index}", f'lv2:symbol "{symbol}"', f'lv2:name "{symbol}"']
    if role in ("GAIN", "BIAS"):
        default = "1.5" if role == "GAIN" else "-0.25"
        values += ["lv2:minimum -2.0", "lv2:maximum 2.0", f"lv2:default {default}"]
    if role in ("OPTIONAL", "CV_OPTIONAL"):
        values.append("lv2:portProperty lv2:connectionOptional")
    if role in ("ATOM_IN", "ATOM_OUT"):
        values.append("atom:bufferType atom:Sequence")
    return "[ " + " ; ".join(values) + " ]"


def build_bundle(directory, cc):
    bundle = directory / "fixture.lv2"
    bundle.mkdir(exist_ok=True, parents=True)
    prefix = ("@prefix lv2: <http://lv2plug.in/ns/lv2core#> .\n"
              "@prefix doap: <http://usefulinc.com/ns/doap#> .\n"
              "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n"
              "@prefix atom: <http://lv2plug.in/ns/ext/atom#> .\n"
              "@prefix buf: <http://lv2plug.in/ns/ext/buf-size#> .\n")
    manifest, ttl, arrays, specs, descriptors = [prefix], [prefix], [], [], []
    features = {"fixed": "fixedBlockLength", "power": "powerOf2BlockLength", "bounded": "boundedBlockLength"}
    for name, roles in PORTS.items():
        uri = PREFIX + name
        manifest.append(f'<{uri}> a lv2:Plugin ; lv2:binary <fixture.so> ; rdfs:seeAlso <fixture.ttl> .\n')
        extra = f"lv2:requiredFeature buf:{features[name]} ; " if name in features else ""
        if name == "unsupported":
            extra = "lv2:requiredFeature <urn:vive:missing-feature> ; "
        ttl.append(f'<{uri}> a lv2:Plugin ; doap:name "{name}" ; {extra}lv2:port ' +
                   ", ".join(port(i, r) for i, r in enumerate(roles)) + " .\n")
        arrays.append(f"static const enum Role {name}_ports[] = {{ " + ", ".join(roles) + " };\n")
        specs.append(f'    {{ "{name}", {name}_ports, {len(roles)} }}')
        descriptors.append(f'    {{ "{uri}", instantiate, connect, activate, run, deactivate, cleanup, NULL }}')
    (bundle / "manifest.ttl").write_text("".join(manifest))
    (bundle / "fixture.ttl").write_text("".join(ttl))
    (bundle / "fixture_registry.h").write_text("".join(arrays) + "static const Spec specs[] = {\n" +
        ",\n".join(specs) + "\n};\nstatic const LV2_Descriptor descriptors[] = {\n" + ",\n".join(descriptors) + "\n};\n")
    cflags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "lv2"], text=True))
    subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-shared", *cflags, "-I", bundle, HERE / "fixture.c",
                    "-o", bundle / "fixture.so"], check=True)
    return directory


def build_upstream_amp(directory, cc, lv2_source):
    source = lv2_source / "plugins/eg-amp.lv2"
    bundle = directory / "eg-amp.lv2"
    bundle.mkdir(parents=True, exist_ok=True)
    manifest = (source / "manifest.ttl.in").read_text().replace("amp@LIB_EXT@", "amp.so")
    (bundle / "manifest.ttl").write_text(manifest)
    shutil.copyfile(source / "amp.ttl", bundle / "amp.ttl")
    cflags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "lv2"], text=True))
    subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", *cflags, source / "amp.c",
                    "-o", bundle / "amp.so"], check=True)
    return directory
