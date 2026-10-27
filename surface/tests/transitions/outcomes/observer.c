/* Independent lifecycle observer for the immediately matched transition. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_transition(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
enum phase { NONE, TXN, LIVE, HELD };
static enum phase state;
static uint64_t identity, close_code;
static bool begin_refused, open_refused, force_close_refused, release_refused, abort_refused;
static struct { char operation[48]; uint64_t identity; } events[8];
static unsigned count;
static void record(const char *operation) {
    if (count == 8) abort();
    snprintf(events[count].operation, sizeof events[count].operation, "%s", operation);
    events[count++].identity = identity;
}
static void require(enum phase expected, uint64_t id) {
    if (state != expected || id != identity) {
        fputs("observer: wrong phase or transaction identity\n", stderr); exit(3);
    }
}
bool rg_begin(uint64_t key, uint64_t *txn) {
    if (state != NONE) abort();
    identity = key; record(begin_refused ? "begin:err" : "begin");
    if (begin_refused) return false;
    *txn = key; state = TXN; return true;
}
bool rg_open(uint64_t txn, uint64_t *cursor) {
    require(TXN, txn); record(open_refused ? "open:err" : "open");
    if (open_refused) return false;
    *cursor = identity + 100; state = LIVE; return true;
}
bool rg_close(uint64_t cursor, uint64_t outcome, uint64_t *why) {
    require(LIVE, cursor - 100); state = HELD;
    if (outcome || force_close_refused) {
        char message[48]; snprintf(message, sizeof message, "close:err:%llu", (unsigned long long)close_code);
        record(message); *why = close_code; return false;
    }
    record("close:ok"); return true;
}
bool rg_release(uint64_t cursor) {
    require(HELD, cursor - 100); state = TXN;
    record(release_refused ? "release:err" : "release:ok"); return !release_refused;
}
bool rg_abort(uint64_t txn) {
    require(TXN, txn); state = NONE;
    record(abort_refused ? "abort:err" : "abort:ok"); return !abort_refused;
}
bool rg_commit(uint64_t txn, uint64_t *receipt) { (void)txn; (void)receipt; abort(); }

int main(int argc, char **argv) {
    if (argc != 10) return 2;
    uint64_t flow = strtoull(argv[1], NULL, 10), key = strtoull(argv[2], NULL, 10);
    uint64_t outcome = strtoull(argv[3], NULL, 10);
    begin_refused = strtoull(argv[4], NULL, 10) != 0;
    open_refused = strtoull(argv[5], NULL, 10) != 0;
    close_code = strtoull(argv[6], NULL, 10);
    force_close_refused = strtoull(argv[7], NULL, 10) != 0;
    release_refused = strtoull(argv[8], NULL, 10) != 0;
    abort_refused = strtoull(argv[9], NULL, 10) != 0;
    const uint64_t sentinel = UINT64_C(0xFEDCBA9876543210);
    uint64_t tag = sentinel, first = sentinel, second = sentinel;
    bool ok = vive_transition(flow, key, outcome, &tag, &first, &second);
    if (state != NONE) { fputs("observer: resource remains live\n", stderr); return 4; }
    if (!ok && (tag != sentinel || first != sentinel || second != sentinel)) return 5;
    printf("{\"status\":\"%s\",\"words\":[", ok ? "returned" : "trap");
    if (ok) printf("%llu,%llu,%llu", (unsigned long long)tag, (unsigned long long)first, (unsigned long long)second);
    fputs("],\"events\":[", stdout);
    for (unsigned i = 0; i < count; ++i)
        printf("%s[\"%s\",%llu]", i ? "," : "", events[i].operation, (unsigned long long)events[i].identity);
    puts("]}"); return 0;
}
