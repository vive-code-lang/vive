/* Untimed observation of allocations made by the compiled Vive clients. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_cc_forwarded_owner(uint64_t *);
extern bool vive_cc_identity(uint64_t *);
extern bool vive_cc_replacement(uint64_t *);
extern bool vive_cc_ring(uint64_t *);
extern bool vive_cc_cluster(uint64_t *);
extern bool vive_cc_set_probe(uint64_t *);
extern bool vive_cc_set_reuse(uint64_t *);
extern bool vive_cc_small_rows(uint64_t *);
extern bool vive_cc_map_growth(uint64_t *);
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
    size_t growth_count, observe_live_children;
    struct backing { size_t attempt, owners; } growth[limit];
    int release_order[limit], deny_at, denied_at;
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

static bool backing_attempt(size_t attempt) {
    /* These clients grow only after all resident and incoming owners exist.
       Discover the actual allocation(s) before replaying any refusal. */
    bool selected = audit.observe_live_children == SIZE_MAX ||
                    (audit.observe_live_children && audit.live_children == audit.observe_live_children);
    if (selected) {
        assert(audit.growth_count < limit);
        audit.growth[audit.growth_count++] = (struct backing){attempt, audit.live_children};
    }
    if ((int)attempt != audit.deny_at) return false;
    assert(selected && audit.denied_at < 0);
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
    /* Ticket/Parcel use owner.new; set_probe uses owner.from for every key,
       so every calloc there is table storage regardless of its word count. */
    bool child = audit.observe_live_children != SIZE_MAX && (count == 3 || count == 5);
    if (!child && backing_attempt(attempt)) return NULL;
    void *ptr = calloc(count, width);
    register_ptr(ptr, count * width, child ? (int)audit.children++ : -1);
    if (child) ++audit.live_children;
    return ptr;
}

void *cc_realloc(void *prev, size_t size) {
    size_t attempt = audit.attempts++;
    assert(size);
    if (backing_attempt(attempt)) return NULL;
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

static void check(const char *name, probe fn, size_t owners_at_growth, int deny_at, uint64_t expected) {
    memset(&audit, 0, sizeof audit);
    audit.observe_live_children = owners_at_growth;
    audit.deny_at = deny_at;
    audit.denied_at = -1;
    uint64_t value = UINT64_MAX;
    assert(fn(&value) && value == expected);
    assert(audit.denied_at == deny_at);
    assert(!audit.live_children && audit.children == audit.releases);
    for (size_t i = 0; i < audit.count; ++i) assert(!audit.slots[i].ptr);
    printf("%s %llu %d\n", name, (unsigned long long)value, audit.denied_at);
}

static void order(const int *ids, size_t n) {
    assert(audit.children == n && !memcmp(audit.release_order, ids, n * sizeof *ids));
}

static void ring_order(bool refused) {
    if (refused) order((int[]){0, 3, 1, 2}, 4);
    else         order((int[]){0, 2, 3, 1}, 4);
}

static void map_order(bool refused) {
    size_t pairs = refused ? 6 : 7, next = 0;
    assert(audit.children == 14 + pairs);
    if (refused) {
        /* The incoming owners remained with the caller. */
        assert(audit.release_order[next++] == 12 && audit.release_order[next++] == 13);
    }
    for (size_t i = 0; i < pairs; ++i) {
        /* Original resident key, original resident value, independent query. */
        assert(audit.release_order[next++] == (int)(2 * i));
        assert(audit.release_order[next++] == (int)(2 * i + 1));
        assert(audit.release_order[next++] == (int)(14 + i));
    }
}

static void check_growth(const char *name, probe fn, size_t live, uint64_t ok, uint64_t refused,
                         void (*ownership)(bool)) {
    check(name, fn, live, -1, ok);
    if (ownership) ownership(false);
    struct backing attempts[limit];
    size_t count = audit.growth_count;
    memcpy(attempts, audit.growth, count * sizeof *attempts);
    for (size_t i = 0; i < count; ++i) {
        check(name, fn, live, (int)attempts[i].attempt, refused);
        if (ownership) ownership(true);
    }
}

static void check_set_probe(void) {
    check("set_probe", vive_cc_set_probe, SIZE_MAX, -1, 577);
    /* Erase resident 1 and 17 with independent queries, then discard the
       duplicate of 33. The missing query for 34 becomes resident 36. */
    int expected[limit] = {0, 33, 16, 34, 35};
    size_t n = 5;
    for (int id = 34, query = 37; id > 0; --id) {
        if (id == 1 || id == 17) continue;
        expected[n++] = id == 34 ? 36 : id - 1;
        expected[n++] = query++;
    }
    order(expected, n);

    /* Discover every backing allocation, then fail each one separately. A
       control array and its key array must roll back independently. */
    size_t count = audit.growth_count;
    struct backing attempts[limit];
    memcpy(attempts, audit.growth, count * sizeof *attempts);
    bool observed_growth = false;
    for (size_t j = 0; j < count; ++j) {
        int incoming = (int)attempts[j].owners;
        observed_growth |= incoming > 0;
        check("set_probe", vive_cc_set_probe, SIZE_MAX, (int)attempts[j].attempt,
              incoming ? 1000 + incoming : 0);
        n = 0;
        if (incoming) expected[n++] = incoming - 1;
        for (int id = incoming - 1, query = incoming; id > 0; --id) {
            expected[n++] = id - 1;      /* unchanged resident */
            expected[n++] = query++;    /* its independently allocated query */
        }
        order(expected, n);
    }
    assert(observed_growth);
}

int main(void) {
    check("forwarded_owner", vive_cc_forwarded_owner, 0, -1, 587);
    order((int[]){0, 1, 2, 3, 4, 5}, 6);
    check("identity", vive_cc_identity, 0, -1, 73);
    /* 0 = resident, 1 = duplicate, 2 = successful lookup, 3 = missing lookup.
       Reading the taken key must free 0, while the caller still owns 2. */
    order((int[]){1, 0, 2, 3}, 4);
    check("replacement", vive_cc_replacement, 0, -1, 4129);
    /* The replaced value and equal incoming key go first in either order. */
    assert(audit.children == 5);
    assert((audit.release_order[0] == 1 && audit.release_order[1] == 2) ||
           (audit.release_order[0] == 2 && audit.release_order[1] == 1));
    assert(audit.release_order[2] == 0 && audit.release_order[3] == 3 &&
           audit.release_order[4] == 4);
    check("full_collision", vive_cc_full_collision, 0, -1, 1);
    check_growth("ring", vive_cc_ring, 3, 1034, 1423, ring_order);
    check_growth("cluster", vive_cc_cluster, 7, 7006, 6006, NULL);
    check_set_probe();
    check("set_reuse", vive_cc_set_reuse, 0, -1, 148);
    check_growth("small_rows", vive_cc_small_rows, SIZE_MAX, 2, 1, NULL);
    check_growth("map_growth", vive_cc_map_growth, 14, 7056, 6042, map_order);
    check("abandon", vive_cc_abandon, 0, -1, 83);
    /* After the deque remainder (0) and missed query (5), the ticket frees
       its stored key (4) and other entry (1,2). The caller can still read
       the separate equal query (6) and extracted value (3). */
    order((int[]){0, 5, 4, 1, 2, 6, 3}, 7);
    check("example", vive_cc_example, 0, -1, 42);
    order((int[]){0}, 1);
    memset(&audit, 0, sizeof audit);
    uint64_t out = UINT64_MAX;
    assert(!vive_cc_fault_probe(&out) && out == UINT64_MAX);
    assert(audit.children == 3 && audit.releases == 3 && !audit.live_children);
    for (size_t i = 0; i < audit.count; ++i) assert(!audit.slots[i].ptr);
}
