"""Compile an observation program against an FFmpeg build and its configured libraries."""
from pathlib import Path
import subprocess


def build_test_client(build: Path, source: Path, output: Path) -> Path:
    output = output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    rules = (".PHONY: vive-api-client\n"
             "vive-api-client: $(FF_DEP_LIBS)\n"
             "\t$(CC) $(CCFLAGS) $(LDFLAGS) $(LDEXEFLAGS) -o \"$(VIVE_CLIENT)\" \"$(VIVE_SOURCE)\" "
             "$(FF_DEP_LIBS) $(FF_EXTRALIBS)\n")
    subprocess.run(["make", "-s", "-C", build, "-f", "Makefile", "-f", "-",
                    f"VIVE_CLIENT={output}", f"VIVE_SOURCE={source.resolve()}", "vive-api-client"],
                   input=rules, text=True, check=True)
    return output
