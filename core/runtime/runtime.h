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

static inline uint64_t vv_rt_ctz(uint64_t word) {
    return word ? (uint64_t)__builtin_ctzll(word) : 64;
}

/* Both offsets may equal the end for an empty copy. Subtract after testing
   the offset so a wrapping sum cannot pass the check. The emitter supplies
   disjoint as a constant from the checked owners and ranges. */
static inline bool vv_rt_copy_cells(uint64_t *dst, uint64_t dst_len, uint64_t d,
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

static inline bool vv_rt_copy(struct vive_row *dst, uint64_t d,
                              const struct vive_row *src, uint64_t s, uint64_t n,
                              bool disjoint) {
    return vv_rt_copy_cells(dst->v.owner.cells, dst->v.owner.length, d,
                            src->v.owner.cells, src->v.owner.length, s, n, disjoint);
}

static inline void vv_rt_swap_banks(struct vive_row *a, struct vive_row *b) {
    struct vive_row tmp = *a;
    *a = *b;
    *b = tmp;
}

#if VIVE_OBSERVE
void vv_rt_record_receipt(uint64_t bank, uint64_t epoch);
void vv_rt_collect_receipts(struct vive_row *rows, size_t count);
#endif
struct vv_rt_allocation_policy {
    bool fail_all, deny_identity;
    uint64_t bank, epoch;
};
extern struct vv_rt_allocation_policy vv_rt_allocation_policy;

static inline bool vv_rt_admits_allocation(uint64_t bank, uint64_t epoch) {
    return !vv_rt_allocation_policy.fail_all &&
        !(vv_rt_allocation_policy.deny_identity && vv_rt_allocation_policy.bank == bank &&
          vv_rt_allocation_policy.epoch == epoch);
}

bool vv_rt_heap_enabled(void);
bool vv_rt_allocation_allowed(const struct vive_row *row, uint64_t count);
void vv_rt_issue(struct vive_row *row);
void vv_rt_retire(struct vive_row *row);
void vv_rt_init_private(struct vive_row *rows, size_t count);
uint64_t vv_rt_reserve_private(size_t count);
void vv_rt_init_private_at(struct vive_row *rows, size_t count, uint64_t first);

/* Both launched arms share one reservation, with the left range first. */
struct vive_bank_pair {
    size_t pending;
    uint64_t first;
};
uint64_t vv_rt_pair_first(struct vive_bank_pair *pair);

void vv_rt_init(struct vive_row *rows, size_t count);
void vv_rt_dispose(struct vive_row *rows, size_t count);
bool vv_rt_allocate(struct vive_row *row, uint64_t count);
bool vv_rt_grow(struct vive_row *row, uint64_t count);
void vv_rt_release(struct vive_row *row);
void vv_rt_forget_saved(struct vive_row *row);
void vv_rt_save(struct vive_row *row, uint64_t value);
bool vv_rt_restore(struct vive_row *row, uint64_t *out);
/* Scalar words use a disjoint array so stores through an owner cannot alias
   the frame's scalar temporaries. A fork splits both arrays at the same cut. */
typedef bool (*vv_rt_procedure)(struct vive_row *, uint64_t *);
bool vv_rt_fork(vv_rt_procedure left, vv_rt_procedure right,
                struct vive_row *all, uint64_t *words, size_t cut);
bool vv_rt_blocking_fork(vv_rt_procedure left, vv_rt_procedure right,
                         struct vive_row *all, uint64_t *words, size_t cut);
void vv_rt_parallel(void *(*run)(void *), void *left, void *right, bool may_wait);

extern bool vv_rt_branch;
extern bool vv_rt_cancel, vv_rt_ack, vv_rt_delivered, vv_rt_channel_io_ok;
bool vv_rt_config(int argc, char **argv);
#if VIVE_OBSERVE
void vv_rt_report_rows(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots);
void vv_rt_report(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots);
#endif

#endif
