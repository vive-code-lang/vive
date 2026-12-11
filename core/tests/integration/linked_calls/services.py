"""Compare private value copies, linked arithmetic and FIFO exchanges."""
import json

from client import CC, CORE, FIXTURES, ROOT, VIVE, Programs, reject, replay, run, service


def services(work):
    programs = Programs(work, CC, (VIVE, "run"))
    service(programs, ROOT, [([], "ok", [7, 8])])
    scalar = CORE / "spec/examples/system-shared-call-target.vive"
    assert json.loads(run(VIVE, "run", scalar)) == {"status": "ok", "result": 27}
    service(programs, scalar, [([], "ok", [27])], observe=True)
    service(programs, CORE / "spec/examples/storage-scalar-slice-append.vive", [([], "ok", [1742])], observe=True)
    (work / "main.vive").write_text(ROOT.read_text())
    leaves = (FIXTURES / "words.vive").read_text()
    mutated = leaves.replace("add out input 1", "add input input 1\n  add out input 1")
    (work / "words.vive").write_text(mutated)
    service(programs, work / "main.vive", [([], "ok", [7, 9])])

    exchanges = [([], "ok", [8]), (["--channel-io-error"], "err", [0]), (["--allocation-fails"], "err", [0])]
    (work / "workers.vive").write_text((FIXTURES / "workers.vive").read_text())
    fork = (FIXTURES / "service.vive").read_text().replace(
        "parallel produce packet | consume result -> done refused refused refused unstarted",
        "fork produce consume with packet @tx -> done refused",
    ).split("unstarted:")[0] + "end\n"
    (work / "fork.vive").write_text(fork)
    for source in (FIXTURES / "service.vive", work / "fork.vive"):
        for result in service(programs, source, exchanges):
            messages = [8] if result["status"] == "ok" else []
            assert result["channel"]["sent"] == result["channel"]["received"] == messages, (source, result)

    (work / "workers.vive").write_text((FIXTURES / "workers.vive").read_text().replace(
        "result:word @rx ok result", "result:word ok result",
    ))
    reject(work / "fork.vive", "protocol state")

    print("Linked services, private copies and FIFO workers matched Reference")


if __name__ == "__main__":
    replay(services)
