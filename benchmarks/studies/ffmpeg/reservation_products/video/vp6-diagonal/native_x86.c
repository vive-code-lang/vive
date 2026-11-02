/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

typedef bool (*Filter)(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct {
    int32_t stride;
    int16_t horizontal[4], vertical[4];
    size_t source_size, dest_size, first, output;
    uint8_t *source, *dest, scratch[88], expected_scratch[88], expected_pixels[64];
} Block;

static bool read_block(FILE *file, Block *block)
{
    if (fread(&block->stride, 4, 1, file) != 1 ||
        fread(block->horizontal, 2, 4, file) != 4 || fread(block->vertical, 2, 4, file) != 4)
        return false;
    int pitch = abs(block->stride);
    block->source_size = 10*pitch + 11;
    block->dest_size = 7*pitch + 8;
    block->first = block->stride < 0 ? 10*pitch : 0;
    block->output = block->stride < 0 ? 7*pitch : 0;
    block->source = malloc(block->source_size);
    block->dest = malloc(block->dest_size);
    memset(block->source, 0xb5, block->source_size);
    memset(block->dest, 0xcd, block->dest_size);
    for (int y = 0; y < 11; y++) {
        uint8_t row[11];
        if (fread(row, 1, 11, file) != 11)
            return false;
        memcpy(block->source+(ptrdiff_t)block->first+y*block->stride, row, 11);
        for (int x = 0; x < 8; x++) {
            int sum = 64;
            for (int k = 0; k < 4; k++)
                sum += block->horizontal[k]*row[x+k];
            block->expected_scratch[8*y+x] = sum < 0 ? 0 : sum > 32767 ? 255 : sum >> 7;
        }
    }
    return fread(block->expected_pixels, 1, 64, file) == 64;
}

static int run_blocks(Filter filter, Block *blocks, unsigned count)
{
    if (ptrace(PTRACE_TRACEME, 0, 0, 0) < 0) {
        perror("PTRACE_TRACEME");
        return 2;
    }
    raise(SIGSTOP);
    for (unsigned i = 0; i < count; i++) {
        Block *b = blocks+i;
        const int16_t *h = b->horizontal, *v = b->vertical;
        if (!filter(b->source, b->source_size, b->dest, b->dest_size, b->scratch, 88,
                    b->first, b->output, (uint64_t)b->stride, h[0], h[1], h[2], h[3], v[0], v[1], v[2], v[3]))
            return 3;
        if (memcmp(b->scratch, b->expected_scratch, 88))
            return 4;
        for (int y = 0; y < 8; y++)
            if (memcmp(b->dest+(ptrdiff_t)b->output+y*b->stride, b->expected_pixels+8*y, 8))
                return 5;
        for (size_t j = 0; j < b->dest_size; j++)
            if (j%(size_t)abs(b->stride) >= 8 && b->dest[j] != 0xcd)
                return 6;
    }
    return 0;
}

static long request(enum __ptrace_request action, pid_t child, void *address, void *value)
{
    errno = 0;
    long result = ptrace(action, child, address, value);
    if (result == -1 && errno) {
        perror("ptrace");
        exit(7);
    }
    return result;
}

static unsigned step_call(pid_t child, uintptr_t entry, long original, struct user_regs_struct regs,
                          uint64_t *visits, uint64_t *outside)
{
    uintptr_t caller = request(PTRACE_PEEKDATA, child, (void *)(uintptr_t)regs.rsp, 0);
    request(PTRACE_POKETEXT, child, (void *)entry, (void *)original);
    regs.rip = entry;
    request(PTRACE_SETREGS, child, 0, &regs);
    unsigned instructions = 0;
    while (regs.rip != caller) {
        intptr_t offset = (intptr_t)regs.rip - (intptr_t)entry;
        if (offset >= 0 && offset < 65536)
            visits[offset]++;
        else
            (*outside)++;
        instructions++;
        request(PTRACE_SINGLESTEP, child, 0, 0);
        int status;
        if (waitpid(child, &status, 0) != child || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP)
            exit(10);
        request(PTRACE_GETREGS, child, 0, &regs);
    }
    return instructions;
}

int main(int argc, char **argv)
{
    if (argc != 4) {
        fprintf(stderr, "usage: %s LIBRARY EXPORT BLOCKS.bin\n", argv[0]);
        return 1;
    }
    void *library = dlopen(argv[1], RTLD_NOW);
    Filter filter = library ? (Filter)dlsym(library, argv[2]) : NULL;
    if (!filter) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    FILE *file = fopen(argv[3], "rb");
    uint8_t magic[4];
    uint32_t count;
    if (!file || fread(magic, 1, 4, file) != 4 || memcmp(magic, "V6D1", 4) || fread(&count, 4, 1, file) != 1)
        return 1;
    Block *blocks = calloc(count, sizeof(*blocks));
    for (unsigned i = 0; i < count; i++)
        if (!read_block(file, blocks+i))
            return 1;
    fclose(file);

    pid_t child = fork();
    if (!child)
        _exit(run_blocks(filter, blocks, count));
    int status;
    waitpid(child, &status, 0);
    if (!WIFSTOPPED(status) || WSTOPSIG(status) != SIGSTOP)
        return 8;
    uintptr_t entry = (uintptr_t)filter;
    long original = request(PTRACE_PEEKTEXT, child, (void *)entry, 0);
    long breakpoint = (original & ~255L) | 0xcc;
    request(PTRACE_POKETEXT, child, (void *)entry, (void *)breakpoint);
    request(PTRACE_CONT, child, 0, 0);

    unsigned calls = 0;
    uint64_t visits[65536] = {0}, outside = 0;
    while (waitpid(child, &status, 0) == child && WIFSTOPPED(status)) {
        struct user_regs_struct regs;
        request(PTRACE_GETREGS, child, 0, &regs);
        if (WSTOPSIG(status) != SIGTRAP || regs.rip != entry+1 || calls >= count)
            return 9;
        unsigned instructions = step_call(child, entry, original, regs, visits, &outside);
        printf("block %u %d %u\n", calls, blocks[calls].stride, instructions);
        calls++;
        request(PTRACE_POKETEXT, child, (void *)entry, (void *)breakpoint);
        request(PTRACE_CONT, child, 0, 0);
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) || calls != count)
        return 11;
    for (unsigned i = 0; i < 65536; i++)
        if (visits[i])
            printf("pc %x %"PRIu64"\n", i, visits[i]);
    printf("outside %"PRIu64"\n", outside);
    return 0;
}
