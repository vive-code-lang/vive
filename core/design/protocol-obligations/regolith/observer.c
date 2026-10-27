#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

enum phase { NONE, TXN, LIVE, HELD, RELEASED, COMMITTED, ABORTED };
static enum phase states[16];
static unsigned opened, closed, released, committed, aborted, nested;
bool vive_run_case(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

bool rg_begin(uint64_t key, uint64_t *txn) {
    assert(key < 16 && states[key] == NONE);
    states[key] = TXN;
    *txn = key;
    return true;
}
bool rg_open(uint64_t txn, uint64_t *cursor) {
    assert(states[txn] == TXN);
    if (txn == 11) return false;
    states[txn] = LIVE;
    *cursor = 40 + txn;
    ++opened;
    return true;
}
bool rg_close(uint64_t cursor, uint64_t outcome, uint64_t *why) {
    uint64_t txn = cursor - 40;
    assert(states[txn] == LIVE);
    states[txn] = HELD;
    ++closed;
    if (!outcome) return true;
    *why = outcome == 2 ? 0 : 73;
    return false;
}
bool rg_release(uint64_t cursor) {
    uint64_t txn = cursor - 40;
    assert(states[txn] == HELD);
    if (txn == 5) {
        uint64_t receipt, primary, failed, why;
        assert(vive_run_case(6, 0, 0, &receipt, &primary, &failed, &why));
        assert(receipt == 6 && primary == 0 && failed == 0 && why == 0);
        assert(states[5] == HELD && states[6] == COMMITTED);
        ++nested;
    }
    states[txn] = RELEASED;
    ++released;
    return txn != 13;
}
bool rg_commit(uint64_t txn, uint64_t *receipt) {
    assert(states[txn] == RELEASED);
    if (txn == 12) return false;
    states[txn] = COMMITTED;
    *receipt = txn;
    ++committed;
    return true;
}
bool rg_abort(uint64_t txn) {
    assert(states[txn] == TXN || states[txn] == RELEASED);
    states[txn] = ABORTED;
    ++aborted;
    return true;
}

int main(void) {
    const uint64_t cases[][3] = {{1, 0, 0}, {2, 17, 0}, {3, 0, 1}, {4, 17, 1},
                                 {5, 0, 0}, {7, 17, 2}, {11, 0, 0}, {12, 0, 0}, {13, 0, 0}};
    for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        uint64_t key = cases[i][0], primary = cases[i][1], outcome = cases[i][2];
        uint64_t receipt = 99, preserved = 99, failed = 99, why = 99;
        bool ok = vive_run_case(key, primary, outcome, &receipt, &preserved, &failed, &why);
        if (key >= 11) {
            assert(!ok && states[key] == ABORTED);
            assert(receipt == 99 && preserved == 99 && failed == 99 && why == 99);
        } else {
            assert(ok && preserved == primary && failed == (outcome != 0));
            assert(why == (outcome == 1 ? 73 : 0));
            assert(receipt == (primary || outcome ? 0 : key));
            assert(states[key] == (receipt ? COMMITTED : ABORTED));
        }
    }
    assert(opened == 9 && closed == opened && released == opened);
    assert(committed == 3 && aborted == 7 && nested == 1);
    printf("transactions=10 open=%u close=%u release=%u commit=%u abort=%u concurrent_owners=%u\n",
           opened, closed, released, committed, aborted, nested + 1);
}
