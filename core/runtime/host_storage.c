// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#if defined(__linux__) && !defined(_DEFAULT_SOURCE)
#define _DEFAULT_SOURCE
#endif
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#if defined(__unix__) || defined(__APPLE__)
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

void vv_heap_drop(uint64_t address) { free((void *)(uintptr_t)address); }

bool vv_host_linux(uint64_t *supported) {
#ifdef __linux__
    *supported = 1;
#else
    *supported = 0;
#endif
    return true;
}

bool vv_page_size(uint64_t *size) {
#ifdef MAP_PRIVATE
    *size = sysconf(_SC_PAGESIZE);
#else
    *size = 0;
#endif
    return true;
}

bool vv_vm_map(uint64_t size, uint64_t descriptor, uint64_t anonymous, uint64_t *address) {
#ifdef MAP_PRIVATE
    int flags = MAP_PRIVATE, prot = PROT_READ, fd = (int)descriptor;
    if (anonymous) {
#ifdef MAP_ANONYMOUS
        flags |= MAP_ANONYMOUS;
        prot |= PROT_WRITE;
        fd = -1;
#else
        return false;
#endif
    }
    void *mapping = mmap(NULL, size, prot, flags, fd, 0);
    if (mapping == MAP_FAILED) return false;
    *address = (uintptr_t)mapping;
    return true;
#else
    return false;
#endif
}

bool vv_vm_trim(uint64_t address, uint64_t size) {
#ifdef MAP_PRIVATE
    return munmap((void *)(uintptr_t)address, size) == 0;
#else
    return false;
#endif
}

void vv_mapping_drop(uint64_t address, uint64_t size) {
    if (size) vv_vm_trim(address, size);
}

bool vv_vm_discard(uint8_t *data, size_t size, uint64_t lazy) {
#ifdef MADV_FREE
    if (lazy) return madvise(data, size, MADV_FREE) == 0;
#endif
#ifdef MADV_DONTNEED
    if (!lazy) return madvise(data, size, MADV_DONTNEED) == 0;
#endif
    return false;
}

bool vv_file_open(const uint8_t *path, size_t length, uint64_t *descriptor) {
    (void)length;
#ifdef O_CLOEXEC
    int fd = open((const char *)path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    *descriptor = (uint64_t)fd;
    return true;
#else
    return false;
#endif
}

bool vv_pagemap_open(uint64_t *descriptor) {
    static const uint8_t path[] = "/proc/self/pagemap";
    return vv_file_open(path, sizeof(path), descriptor);
}

bool vv_fd_size(uint64_t descriptor, uint64_t *size, uint64_t *regular) {
#ifdef O_CLOEXEC
    struct stat status;
    if (fstat((int)descriptor, &status) < 0) return false;
    *size = (uint64_t)status.st_size;
    *regular = S_ISREG(status.st_mode);
    return true;
#else
    return false;
#endif
}

bool vv_pread_all(uint64_t descriptor, uint64_t offset, uint8_t *values, size_t bytes) {
#ifdef O_CLOEXEC
    return pread((int)descriptor, values, bytes, (off_t)offset) == (ssize_t)bytes;
#else
    return false;
#endif
}

void vv_descriptor_drop(uint64_t handle) {
#ifdef O_CLOEXEC
    close((int)handle);
#endif
}
