"""Compare the original and checked frame and device control traces."""
import json
from pathlib import Path
import subprocess

TESTS = Path(__file__).resolve().parent


def frame_cases(builds, out, env, build_executable):
    programs = {
        arm: build_executable(build, out / arm, TESTS / "frame_main.c",
                              (TESTS / "frames_faults.h",), TESTS / "frame_fixture.h")
        for arm, build in builds.items()
    }
    cases = (
        "software", "already-vulkan", "fresh", "cached", "replace", "retry",
        "small-maximum", "large-minimum", "incompatible-format", "any-format",
        "constraints-error", "allocate-error", "hw-transfer", "cpu-map", "cpu-transfer",
        "all-unsupported", "no-transfer-list", "incompatible-transfer", "bad-map",
        "bad-transfer", "bad-properties", "bad-image", "bad-start", "bad-render", "bad-submit",
        "tiles", "transparent", "round-nearest", "round-up", "round-down", "round-zero",
    )
    rows = {}
    for case in cases:
        observed = {}
        for arm, program in programs.items():
            result = subprocess.run([program, case], capture_output=True, env=env, check=True)
            lines = result.stdout.decode().splitlines()
            observed[arm] = {
                "rows": [line for line in lines if not line.startswith("release previous")],
                "retired": next(int(line.split()[-1]) for line in lines if line.startswith("release previous")),
            }
        old, new = observed["stock"], observed["vive"]
        if case == "retry":
            old_results = [line for line in old["rows"] if line.startswith("result ")]
            new_results = [line for line in new["rows"] if line.startswith("result ")]
            assert old_results[0] == new_results[0]
            assert not old_results[-1].startswith("result 0") and new_results[-1].startswith("result 0")
        else:
            assert old["rows"] == new["rows"], (case, observed)
        if case == "replace":
            assert old["retired"] == 0 and new["retired"] == 1
        rows[case] = observed
    (out / "qualification.json").write_text(json.dumps(rows, indent=2) + "\n")
    return len(rows)


def device_cases(builds, out, env, build_executable):
    programs = {
        arm: build_executable(build, out / arm, TESTS / "hardware.c", (TESTS / "device_faults.h",))
        for arm, build in builds.items()
    }
    modes = {
        "0": ("factory", "get-extensions", "sdl-alloc", "instance-option", "device-option",
              "hwdevice", "loader-mismatch", "import", "overlapping-import", "surface",
              "swapchain", "renderer", "output-frame", "resize"),
        "1": ("instance", "optional-extensions", "create-device", "av-device-allocation", "no-families",
              "survey-alloc", "no-decode-family", "decode-families", "av-device-init",
              "surface", "swapchain", "renderer", "output-frame", "resize"),
    }
    rows = {}
    for mode, cases in modes.items():
        for case in cases:
            label = f"{mode}-{case}"
            observed = {}
            for arm, program in programs.items():
                result = subprocess.run([program, mode], capture_output=True, env=env | {"VIVE_VK_CASE": case}, timeout=45)
                lines = result.stdout.decode(errors="replace").splitlines()
                (out / f"{label}-{arm}.stderr").write_bytes(result.stderr)
                observed[arm] = {
                    "exit": result.returncode,
                    "rows": [line for line in lines if not line.startswith("shell releases")],
                    "shell": next((int(line.split()[2]) for line in lines if line.startswith("shell releases")), None),
                }
            old, new = observed["stock"], observed["vive"]
            assert old["exit"] == new["exit"] and old["rows"] == new["rows"], (label, observed)
            assert new["exit"] > 0 and new["shell"] == (0 if case == "factory" else 1), (label, observed)
            if case == "overlapping-import":
                assert "import queues 9 4 / 9 4 / 2 3" in new["rows"]
            if case == "decode-families":
                assert "decode queue 4 1 4" in new["rows"]
            if case == "no-decode-family":
                assert "decode queue 4 -1 0" in new["rows"]
            rows[label] = observed
    (out / "qualification.json").write_text(json.dumps(rows, indent=2) + "\n")
    return len(rows)
