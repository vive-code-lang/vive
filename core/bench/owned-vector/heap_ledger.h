/* Private to a single-threaded, untimed glibc observer. */
#include "alloc_audit.h"
#include <assert.h>
#include <malloc.h>
#include <stdbool.h>
#include <stdint.h>

enum { heap_capacity = 1 << 20 };
static struct heap_entry {
    uintptr_t address;
    size_t requested, usable;
    bool live;
} heap_table[heap_capacity];
static struct allocation_heap heap_counts;
static size_t used_addresses;

static struct heap_entry *heap_entry(uintptr_t address) {
    size_t i = ((address >> 4) * UINT64_C(11400714819323198485)) >> 44;
    while (heap_table[i].address && heap_table[i].address != address)
        i = (i + 1) % heap_capacity;
    return &heap_table[i];
}

static void heap_acquire(void *address, size_t requested) {
    struct heap_entry *entry = heap_entry((uintptr_t)address);
    assert(!entry->live);
    if (!entry->address) {
        ++used_addresses;
        assert(used_addresses < heap_capacity);
    }
    entry->address = (uintptr_t)address;
    entry->requested = requested;
    entry->usable = malloc_usable_size(address);
    entry->live = true;
    ++heap_counts.live_blocks;
    heap_counts.live_requested_bytes += requested;
    heap_counts.live_usable_bytes += entry->usable;
    heap_counts.total_requested_bytes += requested;
    if (heap_counts.peak_requested_bytes < heap_counts.live_requested_bytes)
        heap_counts.peak_requested_bytes = heap_counts.live_requested_bytes;
}

static size_t heap_release(uintptr_t address) {
    struct heap_entry *entry = heap_entry(address);
    assert(entry->live);
    --heap_counts.live_blocks;
    heap_counts.live_requested_bytes -= entry->requested;
    heap_counts.live_usable_bytes -= entry->usable;
    entry->live = false;
    return entry->requested;
}

static void heap_resize(uintptr_t old_address, void *address, size_t requested) {
    heap_release(old_address);
    heap_acquire(address, requested);
}
