/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_SLOTS_H
#define VIVE_SLOTS_H

#include "vive_buffers.h"

#ifndef __cplusplus
/* A circular interval occupies at most two physical runs. Removing an entry
   can split one run. Further fragmentation materializes the original flags
   in the same allocation. Membership, enumeration and drop order remain
   physical-index ordered. The byte region need not be aligned for size_t. */
enum { VV_MAX_RUNS = 3, VV_RUN_BYTES = 1 + 2 * VV_MAX_RUNS * sizeof(size_t) };
typedef struct { size_t lo, hi; } vv_live_run;

static inline unsigned vv_run_count(const unsigned char *p, size_t cap) {
    return cap >= VV_RUN_BYTES && p[0] >= 2 ? (unsigned)(p[0]-1) : 0;
}
static inline vv_live_run vv_run_read(const unsigned char *p, unsigned i) {
    vv_live_run r;
    memcpy(&r.lo, p+1+(2*i)*sizeof(size_t), sizeof(size_t));
    memcpy(&r.hi, p+1+(2*i+1)*sizeof(size_t), sizeof(size_t));
    return r;
}
static inline void vv_runs_write(unsigned char *p, const vv_live_run *runs, unsigned n) {
    p[0] = (unsigned char)(2+n);
    for (unsigned i=0; i<n; ++i) {
        memcpy(p+1+(2*i)*sizeof(size_t), &runs[i].lo, sizeof(size_t));
        memcpy(p+1+(2*i+1)*sizeof(size_t), &runs[i].hi, sizeof(size_t));
    }
}

/* The return tag is 0 for flags and 1+number_of_intervals otherwise. */
static inline void vv_occupancy_grow(unsigned char *to, unsigned char *from,
                                     size_t old, size_t cap, bool compact) {
    unsigned tag = vv_run_count(from, old);
    if (tag) {
        memmove(to, from, 1+(tag-1)*2*sizeof(size_t));
        return;
    }
    if (compact && old < VV_RUN_BYTES && cap >= VV_RUN_BYTES) {
        vv_live_run runs[VV_MAX_RUNS];
        unsigned n = 0;
        size_t i = 0;
        while (i < old) {
            if (!from[i]) { ++i; continue; }
            if (n == VV_MAX_RUNS) break;
            size_t first = i++;
            while (i < old && from[i]) ++i;
            runs[n++] = (vv_live_run){first,i};
        }
        if (i == old) { vv_runs_write(to, runs, n); return; }
    }
    if (old) memmove(to, from, old);
    memset(to+old, 0, cap-old);
}

static inline bool vv_rt_occupancy_range(const unsigned char *p, size_t cap,
                                         size_t lo, size_t hi, bool live) {
    if (lo == hi) return true;
    unsigned tag = vv_run_count(p, cap);
    if (!tag) return hi-lo == 1 ? (p[lo] != 0) == live :
        memchr(p+lo, !live, hi-lo) == NULL;
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r = vv_run_read(p,i);
        if (r.lo >= hi) break;
        if (r.hi > lo) return live && r.lo <= lo && hi <= r.hi;
    }
    return !live;
}

/* Insertion into a vacant interval merges adjacent neighbours. Removing an
   occupied interval splits its containing run. A move is the difference
   followed by the union of its two exposed ends. */
static inline void vv_occupancy_set(unsigned char *p, size_t cap,
                                    size_t lo, size_t hi, bool live) {
    unsigned tag = vv_run_count(p,cap);
    if (!tag) { memset(p+lo,live,hi-lo); return; }
    vv_live_run next[VV_MAX_RUNS+1];
    unsigned n=0;
    bool pending=live;
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r=vv_run_read(p,i);
        if (live) {
            if (pending && r.hi >= lo && r.lo <= hi) {
                if (r.lo < lo) lo=r.lo;
                if (r.hi > hi) hi=r.hi;
                continue;
            }
            if (pending && hi < r.lo) { next[n++]=(vv_live_run){lo,hi}; pending=false; }
            next[n++]=r;
        } else if (r.hi <= lo || r.lo >= hi) next[n++]=r;
        else {
            if (r.lo < lo) next[n++]=(vv_live_run){r.lo,lo};
            if (hi < r.hi) next[n++]=(vv_live_run){hi,r.hi};
        }
    }
    if (pending) next[n++]=(vv_live_run){lo,hi};
    if (n <= VV_MAX_RUNS) { vv_runs_write(p,next,n); return; }
    memset(p,0,cap);
    for (unsigned i=0;i<n;++i) memset(p+next[i].lo,1,next[i].hi-next[i].lo);
}

static inline uint64_t vv_runs_find(const unsigned char *p,unsigned tag,
                                    uint64_t start,uint64_t limit) {
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r=vv_run_read(p,i);
        if (r.hi > start && r.lo < limit) return r.lo > start ? r.lo : start;
    }
    return limit;
}

static inline uint64_t vv_runs_mask(const unsigned char *p,unsigned tag,
                                    size_t start,size_t end) {
    uint64_t result=0;
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r=vv_run_read(p,i);
        size_t lo = r.lo > start ? r.lo : start, hi = r.hi < end ? r.hi : end;
        if (lo < hi) result |= (UINT64_MAX >> (64-(hi-lo))) << (lo-start);
    }
    return result;
}

/* Only the flags need initialization. The element array comes first so it
   keeps the allocator's alignment; the byte flags need no extra padding. */
static inline bool vv_slots_reserve_mode(vv_slots *slots, uint64_t count, size_t elem_size, bool compact) {
    if (count <= slots->cap) return true;
    if (elem_size == SIZE_MAX || count > SIZE_MAX / (elem_size + 1)) return false;
    size_t n = (size_t)count, old = slots->cap;
    unsigned char *data = vv_allocation_result(VV_REALLOC(slots->data, n * (elem_size + 1)));
    if (!data) return false;
    unsigned char *used = data + n * elem_size;
    if (compact) vv_occupancy_grow(used, data + old * elem_size, old, n, true);
    else {
        memmove(used, data + old * elem_size, old);
        memset(used + old, 0, n - old);
    }
    slots->data = data;
    slots->used = used;
    slots->cap = n;
    return true;
}

static inline bool vv_slots_reserve(vv_slots *s, uint64_t count, size_t stride) {
    return vv_slots_reserve_mode(s,count,stride,false);
}
static inline bool vv_slots_reserve_runs(vv_slots *s, uint64_t count, size_t stride) {
    return vv_slots_reserve_mode(s,count,stride,VV_COMPACT_SLOT_METADATA);
}

/* A zero-capacity store is ready to publish even if the native compiler
   keeps reservation out of line. */
static inline bool vv_slots_init_mode(vv_slots *out, uint64_t count, size_t stride, bool compact) {
    vv_slots slots = {NULL, NULL, 0, 0};
    if (count && !vv_slots_reserve_mode(&slots, count, stride, compact)) return false;
    *out = slots;
    return true;
}

static inline bool vv_slots_init_runs(vv_slots *out, uint64_t count, size_t stride) {
    return vv_slots_init_mode(out, count, stride, VV_COMPACT_SLOT_METADATA);
}
static inline bool vv_slots_init(vv_slots *out, uint64_t count, size_t stride) {
    return vv_slots_init_mode(out, count, stride, false);
}

/* A destination arena uses byte membership until the last borrower joins.
   Reservation and publication both exclude further claims. Worker return
   and join order the payload writes before the first possible reader.
   Only cancellation needs to change the byte again. */
static inline bool vv_destination_claim(const vv_slots *arena, uint64_t index, size_t *ticket) {
    unsigned char vacant = 0;
    if (index >= arena->cap ||
        !__atomic_compare_exchange_n(&arena->used[index], &vacant, 1, false,
                                     __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return false;
    *ticket = (size_t)index;
    return true;
}

static inline void vv_destination_cancel(const vv_slots *arena, size_t ticket) {
    __atomic_store_n(&arena->used[ticket], 0, __ATOMIC_RELEASE);
}

static inline vv_slots vv_destinations_finish(vv_slots arena) {
    for (size_t i = 0; i < arena.cap; ++i) arena.len += arena.used[i];
    return arena;
}

static inline bool vv_slots_vacant(const vv_slots *s, uint64_t i) {
    return i < s->cap && !s->used[i];
}

/* A put/take can commit membership together with its test because the
   following typed move cannot refuse. Extending either end of a single
   run changes one endpoint. Only a split or merge normalizes the run set. */
static inline bool vv_slots_change_one(vv_slots *s, size_t i, bool put) {
    if (i >= s->cap) return false;
    unsigned char *p = s->used;
    unsigned tag = VV_COMPACT_SLOT_METADATA ? vv_run_count(p, s->cap) : 0;
    if (!tag) {
        if ((p[i] != 0) == put) return false;
        p[i] = put;
    } else if (tag == 1) {
        if (!put) return false;
        vv_live_run only = {i,i+1};
        vv_runs_write(p,&only,1);
    } else {
        /* For a wrapped interval the two physical endpoints are independent.
           Merging two neighbouring runs uses the general transition. */
        for (unsigned j = 0; j + 1 < tag; ++j) {
            vv_live_run r = vv_run_read(p,j);
            unsigned char *bounds = p+1+2*j*sizeof(size_t);
            if (i >= r.lo && i < r.hi) {
                if (put) return false;
                if (r.hi-r.lo > 1 && (i == r.lo || i+1 == r.hi)) {
                    if (i == r.lo) { ++r.lo; memcpy(bounds,&r.lo,sizeof(size_t)); }
                    else { --r.hi; memcpy(bounds+sizeof(size_t),&r.hi,sizeof(size_t)); }
                    goto done;
                }
                break;
            }
            if (put && i+1 == r.lo && (!j || vv_run_read(p,j-1).hi != i)) {
                memcpy(bounds,&i,sizeof(size_t));
                goto done;
            }
            if (put && i == r.hi && (j+2 == tag || vv_run_read(p,j+1).lo != i+1)) {
                ++r.hi;
                memcpy(bounds+sizeof(size_t),&r.hi,sizeof(size_t));
                goto done;
            }
        }
        if (vv_rt_occupancy_range(p,s->cap,i,i+1,true) == put) return false;
        vv_occupancy_set(p,s->cap,i,i+1,put);
    }
done:
    if (put) ++s->len; else --s->len;
    return true;
}

static inline bool vv_slots_has_runs(const vv_slots *s, uint64_t i) {
    return i < s->cap && vv_rt_occupancy_range(s->used,s->cap,i,i+1,true);
}

static inline bool vv_slots_vacant_runs(const vv_slots *s, uint64_t i) {
    return i < s->cap && vv_rt_occupancy_range(s->used,s->cap,i,i+1,false);
}

static inline uint64_t vv_slots_find_runs(const vv_slots *s, uint64_t start, uint64_t limit) {
    if (start >= limit || start >= s->cap) return limit;
    unsigned tag = vv_run_count(s->used, s->cap);
    return tag ? vv_runs_find(s->used, tag, start, limit) : vv_slots_find(s, start, limit);
}
static inline uint64_t vv_slots_mask_runs(const vv_slots *s, uint64_t start) {
    if (start >= s->cap) return 0;
    unsigned tag = vv_run_count(s->used, s->cap);
    size_t count = s->cap-start < 64 ? s->cap-start : 64;
    return tag ? vv_runs_mask(s->used, tag, start, start+count) : vv_slots_mask(s, start);
}

/* Move opaque residents without copying their custody. The overlapping
   portion remains occupied and only the two exposed ends change flags. */
static inline bool vv_slots_move_within_mode(vv_slots *s, uint64_t first, uint64_t stop,
                                            uint64_t dest, size_t stride, bool runs) {
    if (first > stop || stop > s->cap || dest > s->cap || stop - first > s->cap - dest)
        return false;
    size_t count = (size_t)(stop - first);
    if (!count) return true;
    unsigned char *data = s->data;
    /* Distinct slots cannot overlap. Copy one resident at its known stride. */
    if (!runs && count == 1 && first != dest) {
        if (!s->used[first] || s->used[dest] == 1) return false;
        memcpy(data + dest * stride, data + first * stride, stride);
        s->used[first] = 0;
        s->used[dest] = 1;
        return true;
    }
    if (runs ? !vv_rt_occupancy_range(s->used, s->cap, first, stop, true) :
               memchr(s->used + first, 0, stop - first) != NULL) return false;
    if (first == dest) return true;
    size_t distance = first < dest ? dest - first : first - dest;
    size_t exposed = distance < count ? distance : count;
    size_t incoming = dest < first ? dest : dest + count - exposed;
    size_t outgoing = dest < first ? stop - exposed : first;
    if (runs ? !vv_rt_occupancy_range(s->used, s->cap, incoming, incoming+exposed, false) :
               memchr(s->used + incoming, 1, exposed) != NULL) return false;
    memmove(data + dest * stride, data + first * stride, count * stride);
    if (runs) {
        vv_occupancy_set(s->used, s->cap, outgoing, outgoing+exposed, false);
        vv_occupancy_set(s->used, s->cap, incoming, incoming+exposed, true);
    } else {
        memset(s->used + outgoing, 0, exposed);
        memset(s->used + incoming, 1, exposed);
    }
    return true;
}

/* The ranges are disjoint and have equal size. Copying fixed-size blocks
   lets the compiler exchange several opaque residents at a time. */
static inline void vv_swap_byte_blocks(unsigned char *restrict a, unsigned char *restrict b, size_t n) {
    unsigned char temp[256];
    while (n >= sizeof(temp)) {
        memcpy(temp, a, sizeof(temp));
        memcpy(a, b, sizeof(temp));
        memcpy(b, temp, sizeof(temp));
        a += sizeof(temp);
        b += sizeof(temp);
        n -= sizeof(temp);
    }
    if (n) {
        memcpy(temp, a, n);
        memcpy(a, b, n);
        memcpy(b, temp, n);
    }
}

/* Rotate two initialized runs. Occupancy and owner identities stay with
   the same backing, and all refusal checks precede the first byte move. */
static inline bool vv_slots_rotate_mode(vv_slots *s, uint64_t first, uint64_t cut,
                                        uint64_t stop, size_t stride, bool runs) {
    if (first > cut || cut > stop || stop > s->cap) return false;
    if (first == stop) return true;
    if (runs ? !vv_rt_occupancy_range(s->used, s->cap, first, stop, true) :
               memchr(s->used + first, 0, stop - first) != NULL) return false;
    if (cut == first || cut == stop) return true;
    unsigned char *start = (unsigned char *)s->data + first * stride;
    size_t left = (cut-first) * stride, right = (stop-cut) * stride;
    unsigned char temp[256];
    while (left > sizeof(temp) && right > sizeof(temp)) {
        if (left <= right) {
            vv_swap_byte_blocks(start, start + left, left);
            start += left;
            right -= left;
        } else {
            vv_swap_byte_blocks(start + left - right, start + left, right);
            left -= right;
        }
    }
    if (!left || !right) return true;
    if (left <= right) {
        memcpy(temp, start, left);
        memmove(start, start + left, right);
        memcpy(start + right, temp, left);
    } else {
        memcpy(temp, start + left, right);
        memmove(start + right, start, left);
        memcpy(start, temp, right);
    }
    return true;
}

static inline bool vv_slots_move_within(vv_slots *s, uint64_t first, uint64_t stop, uint64_t dest, size_t stride) {
    return vv_slots_move_within_mode(s, first, stop, dest, stride, false);
}
static inline bool vv_slots_move_within_runs(vv_slots *s, uint64_t first, uint64_t stop, uint64_t dest, size_t stride) {
    return vv_slots_move_within_mode(s, first, stop, dest, stride, true);
}
static inline bool vv_slots_rotate(vv_slots *s, uint64_t first, uint64_t cut, uint64_t stop, size_t stride) {
    return vv_slots_rotate_mode(s, first, cut, stop, stride, false);
}
static inline bool vv_slots_rotate_runs(vv_slots *s, uint64_t first, uint64_t cut, uint64_t stop, size_t stride) {
    return vv_slots_rotate_mode(s, first, cut, stop, stride, true);
}

/* Generated typed moves call these after checking the source or destination. */
static inline void vv_slots_occupy_runs(vv_slots *s, size_t i) {
    vv_occupancy_set(s->used,s->cap,i,i+1,true);
    ++s->len;
}

static inline void vv_slots_vacate_runs(vv_slots *s, size_t i) {
    vv_occupancy_set(s->used,s->cap,i,i+1,false);
    --s->len;
}

static inline void vv_slots_occupy(vv_slots *s, size_t i) {
    s->used[i] = 1;
    ++s->len;
}
static inline void vv_slots_vacate(vv_slots *s, size_t i) {
    s->used[i] = 0;
    --s->len;
}

/* The caller has already dropped every occupied element. */
static inline void vv_slots_free(vv_slots *s) {
    VV_FREE(s->data);
    s->data = NULL;
    s->used = NULL;
    s->len = s->cap = 0;
}

#endif /* !__cplusplus */

#endif
