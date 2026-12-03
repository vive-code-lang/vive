#ifndef VIVE_NATIVE_RUNTIME_H
#define VIVE_NATIVE_RUNTIME_H

#include <stdbool.h>
#include <stddef.h>
#include <string.h>
#include <stdint.h>

/* Enable the reference-machine trace for conformance runs. */
#ifndef VIVE_OBSERVE
#define VIVE_OBSERVE 0
#endif

struct vive_node;

struct vive_row {
    union {
        uint64_t word;
        struct {
            uint64_t *cells;
            uint64_t length;
#if VIVE_OBSERVE
            uint64_t epoch;
#endif
        } owner;
    } v;
    uint64_t bank;
    uint64_t next;
    struct vive_node *saved;
#if VIVE_OBSERVE
    struct vive_node *receipts;
#endif
};

static inline uint64_t vive_ctz(uint64_t word) {
    return word ? (uint64_t)__builtin_ctzll(word) : 64;
}

/* Both offsets may equal the end for an empty copy. Subtract after testing
   the offset so a wrapping sum cannot pass the check. The emitter supplies
   disjoint as a constant from the checked owners and ranges. */
static inline bool vive_copy_cells(uint64_t *dst, uint64_t dst_len, uint64_t d,
                                   const uint64_t *src, uint64_t src_len, uint64_t s,
                                   uint64_t n, bool disjoint) {
    if (d > dst_len || n > dst_len - d || s > src_len || n > src_len - s)
        return false;
    if (n) {
        if (disjoint) memcpy(dst + d, src + s, n * sizeof *dst);
        else memmove(dst + d, src + s, n * sizeof *dst);
    }
    return true;
}

static inline bool vive_copy(struct vive_row *dst, uint64_t d,
                             const struct vive_row *src, uint64_t s, uint64_t n,
                             bool disjoint) {
    return vive_copy_cells(dst->v.owner.cells, dst->v.owner.length, d,
                           src->v.owner.cells, src->v.owner.length, s, n, disjoint);
}

static inline void vive_swap_banks(struct vive_row *a, struct vive_row *b) {
    struct vive_row tmp = *a;
    *a = *b;
    *b = tmp;
}

#if VIVE_OBSERVE
void vive_record_receipt(uint64_t bank, uint64_t epoch);
void vive_collect_receipts(struct vive_row *rows, size_t count);
#endif
struct vive_allocation_policy {
    bool fail_all, deny_identity;
    uint64_t bank, epoch;
};
extern struct vive_allocation_policy vive_allocation_policy;

static inline bool vv_admits_allocation(uint64_t bank, uint64_t epoch) {
    return !vive_allocation_policy.fail_all &&
        !(vive_allocation_policy.deny_identity && vive_allocation_policy.bank == bank &&
          vive_allocation_policy.epoch == epoch);
}

bool vive_heap_enabled(void);
bool vive_allocation_allowed(const struct vive_row *row, uint64_t count);
void vive_issue(struct vive_row *row);
void vive_retire(struct vive_row *row);
void vive_init_private(struct vive_row *rows, size_t count);
uint64_t vive_reserve_private(size_t count);
void vive_init_private_at(struct vive_row *rows, size_t count, uint64_t first);

/* Both launched arms share one reservation, with the left range first. */
struct vive_bank_pair {
    size_t pending;
    uint64_t first;
};
uint64_t vive_pair_first(struct vive_bank_pair *pair);

void vive_init(struct vive_row *rows, size_t count);
void vive_dispose(struct vive_row *rows, size_t count);
bool vive_allocate(struct vive_row *row, uint64_t count);
bool vive_grow(struct vive_row *row, uint64_t count);
void vive_release(struct vive_row *row);
void vive_forget_saved(struct vive_row *row);
void vive_save(struct vive_row *row, uint64_t value);
bool vive_restore(struct vive_row *row, uint64_t *out);
/* Scalar words use a disjoint array so stores through an owner cannot alias
   the frame's scalar temporaries. A fork splits both arrays at the same cut. */
typedef bool (*vive_procedure)(struct vive_row *, uint64_t *);
bool vive_fork(vive_procedure left, vive_procedure right,
               struct vive_row *all, uint64_t *words, size_t cut);
bool vive_blocking_fork(vive_procedure left, vive_procedure right,
                       struct vive_row *all, uint64_t *words, size_t cut);
void vive_parallel(void *(*run)(void *), void *left, void *right, bool may_wait);

extern bool vive_branch;
extern bool vive_cancel, vive_ack, vive_delivered, vive_channel_io_ok;
bool vive_config(int argc, char **argv);
#if VIVE_OBSERVE
void vive_report_rows(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots);
void vive_report(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots);
#endif

#endif
