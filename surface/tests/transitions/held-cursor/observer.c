/* Independent synchronous provider: only begin/abort may be called here. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

bool vive_transaction(uint64_t, uint64_t, uint64_t *, uint64_t *);
static bool begin_refused, abort_refused, active, wrong_identity;
static uint64_t identity;
static struct { const char *kind; uint64_t id; } events[4];
static unsigned count;
static void record(const char *kind, uint64_t id) {
    if (count == 4) abort();
    events[count].kind = kind; events[count++].id = id;
}
bool rg_begin(uint64_t key, uint64_t *txn) {
    if (active) abort();
    record("begin", key);
    if (begin_refused) return false;
    active = true; identity = key; *txn = key;
    return true;
}
bool rg_abort(uint64_t txn) {
    if (!active || txn != identity) wrong_identity = true;
    active = false; record("abort", txn);
    return !abort_refused;
}
bool rg_open(uint64_t t, uint64_t *h) { (void)t; (void)h; abort(); }
bool rg_close(uint64_t h, uint64_t o, uint64_t *w) { (void)h; (void)o; (void)w; abort(); }
bool rg_release(uint64_t h) { (void)h; abort(); }
bool rg_commit(uint64_t t, uint64_t *r) { (void)t; (void)r; abort(); }

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    uint64_t flow = strtoull(argv[1], NULL, 10), key = strtoull(argv[2], NULL, 10);
    begin_refused = strtoull(argv[3], NULL, 10) != 0;
    abort_refused = strtoull(argv[4], NULL, 10) != 0;
    const uint64_t sentinel = UINT64_C(0xFEDCBA9876543210);
    uint64_t tag = sentinel, payload = sentinel;
    bool ok = vive_transaction(flow, key, &tag, &payload);
    if (active) { fputs("observer: unreleased transaction\n", stderr); return 3; }
    if (wrong_identity) { fputs("observer: wrong transaction identity\n", stderr); return 4; }
    if (!ok && (tag != sentinel || payload != sentinel)) return 5;
    printf("{\"status\":\"%s\",\"words\":[", ok ? "returned" : "trap");
    if (ok) printf("%llu,%llu", (unsigned long long)tag, (unsigned long long)payload);
    fputs("],\"events\":[", stdout);
    for (unsigned i = 0; i < count; ++i)
        printf("%s[\"%s\",%llu]", i ? "," : "", events[i].kind, (unsigned long long)events[i].id);
    puts("]}");
    return 0;
}
