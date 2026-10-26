/* Untimed test of the public C export. Only the emitted translation units
   use the replacement allocators; the driver uses the system allocator. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_entry(uint64_t *);
extern bool vive_pair(uint64_t *);
extern bool vive_pair_drop(uint64_t *);
extern bool vive_empty(uint64_t *);
extern bool vive_mixed(uint64_t *);

enum { max_children = 4 };
static struct {
    uint64_t *child[max_children];
    size_t lengths[max_children], attempts, allocations, releases, release_order[max_children];
    uint64_t release_value[max_children];
    void *backing;
    size_t bytes, grows;
    bool deny_initial, deny_growth;
    size_t deny_owner;
} audit;

void *audit_calloc(size_t count, size_t size) {
    ++audit.attempts;
    if (audit.attempts == audit.deny_owner) return NULL;
    assert(audit.allocations < max_children && size == sizeof(uint64_t));
    size_t id = audit.allocations++;
    audit.child[id] = calloc(count, size);
    assert(audit.child[id] && count);
    audit.lengths[id] = count;
    return audit.child[id];
}

/* Confirm that growth operates on an outer allocation containing the
   *original* child pointer, then force relocation of the outer allocation. */
void *audit_realloc(void *old, size_t n) {
    assert(n && old == audit.backing);
    if (!old && audit.deny_initial) return NULL;
    if (old) {
        ++audit.grows;
        bool saw_child = false;
        for (size_t i = 0; i + sizeof(void *) <= audit.bytes; ++i)
            if (!memcmp((unsigned char *)old + i, &audit.child[0], sizeof(void *))) {
                saw_child = true;
                break;
            }
        assert(saw_child);
        if (audit.deny_growth) return NULL;
    }
    void *fresh = malloc(n);
    assert(fresh);
    if (old) {
        assert(n > audit.bytes && fresh != old);
        memcpy(fresh, old, audit.bytes);
        free(old);
    }
    audit.backing = fresh;
    audit.bytes = n;
    return fresh;
}

void audit_free(void *ptr) {
    if (!ptr) return;
    if (ptr == audit.backing) {
        audit.backing = NULL;
    } else {
        size_t id = 0;
        while (id < audit.allocations && ptr != audit.child[id]) ++id;
        assert(id < audit.allocations && audit.releases < audit.allocations);
        audit.release_order[audit.releases] = id;
        audit.release_value[audit.releases++] = audit.child[id][audit.lengths[id] - 1];
        audit.child[id] = NULL;
    }
    free(ptr);
}

static void ended(size_t allocated) {
    assert(!audit.backing && audit.allocations == allocated && audit.releases == allocated);
    for (size_t i = 0; i < allocated; ++i) assert(!audit.child[i]);
}

int main(void) {
    uint64_t out = UINT64_MAX;
    for (unsigned deny = 0; deny < 2; ++deny) {
        memset(&audit, 0, sizeof audit);
        audit.deny_growth = deny;
        assert(vive_entry(&out) && out == (deny ? 1020 : 14));
        ended(2);
        assert(audit.grows == 1 && audit.attempts == 2);
        /* The popped/returned child goes first. The resident one is freed by
           vector destruction on success and by a second pop after refusal. */
        assert(audit.release_order[0] == 1 && audit.release_value[0] == 7);
        assert(audit.release_order[1] == 0 && audit.release_value[1] == 3);
    }

    memset(&audit, 0, sizeof audit);
    assert(vive_pair(&out) && out == 78);
    ended(2);
    assert(audit.release_order[0] == 0 && audit.release_value[0] == 31);
    assert(audit.release_order[1] == 1 && audit.release_value[1] == 47);

    memset(&audit, 0, sizeof audit);
    assert(vive_pair_drop(&out) && out == 1);
    ended(2);
    assert(audit.release_order[0] == 1 && audit.release_value[0] == 47);
    assert(audit.release_order[1] == 0 && audit.release_value[1] == 31);

    for (size_t deny = 1; deny <= 2; ++deny) {
        memset(&audit, 0, sizeof audit);
        audit.deny_owner = deny;
        out = UINT64_MAX;
        assert(!vive_pair(&out) && out == UINT64_MAX);
        ended(deny - 1);
        assert(audit.attempts == deny);
        if (deny == 2)
            assert(audit.release_order[0] == 0 && audit.release_value[0] == 31);
    }

    memset(&audit, 0, sizeof audit);
    audit.deny_initial = true;
    out = UINT64_MAX;
    assert(!vive_entry(&out) && out == UINT64_MAX);
    ended(0);
    assert(audit.attempts == 0);

    memset(&audit, 0, sizeof audit);
    assert(vive_empty(&out) && out == 23);
    ended(0);

    memset(&audit, 0, sizeof audit);
    assert(vive_mixed(&out) && out == 92);
    ended(4);
    puts("native: moved child addresses, forced backing relocation/refusal, partial construction, empty pop, mixed specializations and exact frees passed");
}
