/* Untimed observation of allocations made by the compiled Vive clients. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_cc_identity(uint64_t *);
extern bool vive_cc_replacement(uint64_t *);
extern bool vive_cc_ring(uint64_t *);
extern bool vive_cc_cluster(uint64_t *);
extern bool vive_cc_full_collision(uint64_t *);
extern bool vive_cc_abandon(uint64_t *);
extern bool vive_cc_example(uint64_t *);
extern bool vive_cc_fault_probe(uint64_t *);

enum { limit = 512 };
struct allocation {
    void *ptr;
    size_t bytes;
    int child;              /* -1 for a table/ring allocation */
};
static struct {
    struct allocation slots[limit];
    size_t count, attempts, children, live_children, releases;
    int release_order[limit], deny_when_live, skip, denied_at;
} audit;

static void register_ptr(void *ptr, size_t bytes, int child) {
    assert(ptr && audit.count < limit);
    audit.slots[audit.count++] = (struct allocation){ptr, bytes, child};
}

static struct allocation *lookup(void *ptr) {
    for (size_t i = 0; i < audit.count; ++i)
        if (audit.slots[i].ptr == ptr) return &audit.slots[i];
    abort();                /* invalid free, including a second free */
}

static bool deny(size_t attempt) {
    if (audit.deny_when_live <= 0 || audit.live_children != (size_t)audit.deny_when_live)
        return false;
    if (audit.skip-- > 0) return false;
    assert(audit.denied_at < 0);
    audit.denied_at = (int)attempt;
    return true;
}

/* owner.from initializes from words, without calloc's zero-fill. */
void *cc_malloc(size_t bytes) {
    ++audit.attempts;
    void *ptr = malloc(bytes);
    register_ptr(ptr, bytes, (int)audit.children++);
    ++audit.live_children;
    return ptr;
}

void *cc_calloc(size_t count, size_t width) {
    size_t attempt = audit.attempts++;
    assert(width == sizeof(uint64_t));
    /* Slots use realloc; the map's power-of-two hash cache uses calloc. */
    bool child = count == 3 || count == 5;
    if (!child && deny(attempt)) return NULL;
    void *ptr = calloc(count, width);
    register_ptr(ptr, count * width, child ? (int)audit.children++ : -1);
    if (child) ++audit.live_children;
    return ptr;
}

void *cc_realloc(void *prev, size_t size) {
    size_t attempt = audit.attempts++;
    assert(size);
    if (deny(attempt)) return NULL;
    void *ptr = malloc(size);
    if (prev) {
        struct allocation *old = lookup(prev);
        assert(old->child == -1 && size >= old->bytes);
        memcpy(ptr, prev, old->bytes);
        old->ptr = NULL;
        free(prev);
    }
    register_ptr(ptr, size, -1);
    return ptr;
}

void cc_free(void *ptr) {
    if (!ptr) return;
    struct allocation *slot = lookup(ptr);
    if (slot->child >= 0) {
        audit.release_order[audit.releases++] = slot->child;
        --audit.live_children;
    }
    slot->ptr = NULL;
    free(ptr);
}

typedef bool (*probe)(uint64_t *);

static void check(const char *name, probe fn, int deny, int skip, uint64_t expected) {
    memset(&audit, 0, sizeof audit);
    audit.deny_when_live = deny;
    audit.skip = skip;
    audit.denied_at = -1;
    uint64_t value = UINT64_MAX;
    assert(fn(&value) && value == expected);
    assert((audit.denied_at >= 0) == (deny != 0));
    assert(!audit.live_children && audit.children == audit.releases);
    for (size_t i = 0; i < audit.count; ++i) assert(!audit.slots[i].ptr);
    printf("%s %llu %d\n", name, (unsigned long long)value, audit.denied_at);
}

static void order(const int *ids, size_t n) {
    assert(audit.children == n && !memcmp(audit.release_order, ids, n * sizeof *ids));
}

int main(void) {
    check("identity", vive_cc_identity, 0, 0, 73);
    /* 0 = resident, 1 = duplicate, 2 = successful lookup, 3 = missing lookup.
       Reading the taken key must free 0, while the caller still owns 2. */
    order((int[]){1, 0, 2, 3}, 4);
    check("replacement", vive_cc_replacement, 0, 0, 4129);
    /* The replaced value and equal incoming key go first in either order. */
    assert(audit.children == 5);
    assert((audit.release_order[0] == 1 && audit.release_order[1] == 2) ||
           (audit.release_order[0] == 2 && audit.release_order[1] == 1));
    assert(audit.release_order[2] == 0 && audit.release_order[3] == 3 &&
           audit.release_order[4] == 4);
    check("full_collision", vive_cc_full_collision, 0, 0, 1);
    check("ring", vive_cc_ring, 0, 0, 1034);
    order((int[]){0, 2, 3, 1}, 4);
    check("ring", vive_cc_ring, 3, 0, 1423);
    order((int[]){0, 3, 1, 2}, 4);
    check("cluster", vive_cc_cluster, 0, 0, 7006);
    /* Refuse each replacement allocation: keys, values, and cached hashes. */
    for (int stage = 0; stage < 3; ++stage) check("cluster", vive_cc_cluster, 7, stage, 6006);
    check("abandon", vive_cc_abandon, 0, 0, 83);
    /* Dropping the deque ticket frees 31, dropping the map ticket frees 47;
       the caller still owns and reads 83 before freeing it. */
    order((int[]){0, 1, 2}, 3);
    check("example", vive_cc_example, 0, 0, 42);
    order((int[]){0}, 1);
    memset(&audit, 0, sizeof audit);
    uint64_t out = UINT64_MAX;
    assert(!vive_cc_fault_probe(&out) && out == UINT64_MAX);
    assert(audit.children == 3 && audit.releases == 3 && !audit.live_children);
    for (size_t i = 0; i < audit.count; ++i) assert(!audit.slots[i].ptr);
}
