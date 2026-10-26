set -o pipefail
cd /root/code/vive-code-lang/.research-cache/defradb-go-20261025
GOTOOLCHAIN=local \
GOCACHE=/root/code/vive-code-lang/.research-cache/semantic-probes-go/build-cache \
GOMODCACHE=/root/code/vive-code-lang/.research-cache/semantic-probes-go/mod-cache \
GOMAXPROCS=4 \
go test -mod=readonly -vet=off -p=4 -count=1 -v \
  -run '^TestDefraLensGoHelperProbe$' \
  -overlay=/root/code/jeffniu-codex-workdir/work/2026-10-25/defralens-vive-defradb-design/go-helper-probes/overlay.json \
  ./internal/connor 2>&1 | tee /root/code/jeffniu-codex-workdir/work/2026-10-25/defralens-vive-defradb-design/go-helper-probes/go-test.log
