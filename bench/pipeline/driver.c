#define _POSIX_C_SOURCE 200809L
#include <err.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>

uint32_t colang_index(const uint8_t *restrict src, size_t n,
                      size_t *restrict offsets, size_t capacity,
                      size_t *restrict written, size_t *restrict offset);

struct job {
    const uint8_t *data;
    uint32_t length, capacity;
    size_t first_slot, written, offset;
    uint32_t status;
};

struct worker {
    struct job *jobs;
    size_t *slots;
    size_t count, id, stride, passes;
    pthread_t thread;
};

static void *array(size_t n, size_t width) {
    if (n > SIZE_MAX / width) errx(1, "allocation exceeds address space");
    void *p = malloc((n ? n : 1) * width);
    if (!p) err(1, "malloc");
    return p;
}

static size_t positive_size(const char *s) {
    char *end;
    errno = 0;
    unsigned long n = strtoul(s, &end, 10);
    if (*s < '0' || *s > '9' || *end || !n || errno)
        errx(1, "expected a positive integer, got %s", s);
    return n;
}

static uint8_t *read_file(const char *path, size_t *length) {
    FILE *in = fopen(path, "rb");
    if (!in) err(1, "%s", path);
    struct stat st;
    if (fstat(fileno(in), &st)) err(1, "%s", path);
    *length = (size_t)st.st_size;
    uint8_t *data = array(*length, 1);
    if (fread(data, 1, *length, in) != *length) {
        if (ferror(in)) err(1, "%s", path);
        errx(1, "%s: short read", path);
    }
    if (fclose(in)) err(1, "%s", path);
    return data;
}

/* This benchmark targets little-endian x86-64. Headers may be unaligned. */
static uint32_t read_word(const uint8_t **cursor, const uint8_t *end) {
    uint32_t word;
    if ((size_t)(end - *cursor) < sizeof(word)) errx(1, "truncated batch header");
    memcpy(&word, *cursor, sizeof(word));
    *cursor += sizeof(word);
    return word;
}

static void *process(void *arg) {
    struct worker *w = arg;
    for (size_t pass = 0; pass < w->passes; ++pass) {
        for (size_t i = w->id; i < w->count; i += w->stride) {
            struct job *j = &w->jobs[i];
            j->status = colang_index(j->data, j->length, w->slots + j->first_slot,
                                     j->capacity, &j->written, &j->offset);
        }
    }
    return NULL;
}

static uint64_t now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) err(1, "clock_gettime");
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

static size_t write_index(const char *path, const struct job *jobs,
                          size_t count, const size_t *slots) {
    size_t entries = 0;
    for (size_t i = 0; i < count; ++i) entries += jobs[i].written;
    const size_t words = 1 + 3 * count + entries;
    uint32_t *out = array(words, sizeof(*out));
    uint32_t *next = out;
    *next++ = (uint32_t)count;
    for (size_t i = 0; i < count; ++i) {
        const struct job *j = &jobs[i];
        *next++ = j->status;
        *next++ = (uint32_t)j->written;
        *next++ = (uint32_t)j->offset;
        for (size_t k = 0; k < j->written; ++k)
            *next++ = (uint32_t)slots[j->first_slot + k];
    }
    FILE *file = fopen(path, "wb");
    if (!file) err(1, "%s", path);
    if (fwrite(out, sizeof(*out), words, file) != words) err(1, "%s", path);
    if (fclose(file)) err(1, "%s", path);
    free(out);
    return entries;
}

int main(int argc, char **argv) {
    if (argc != 5) errx(2, "usage: %s INPUT OUTPUT WORKERS PASSES", argv[0]);
    size_t workers = positive_size(argv[3]);
    size_t passes = positive_size(argv[4]);
    size_t length;
    uint8_t *image = read_file(argv[1], &length);
    const uint8_t *cursor = image, *end = image + length;
    size_t count = read_word(&cursor, end);
    if (count && passes > SIZE_MAX / count) errx(1, "call count exceeds address space");
    struct job *jobs = array(count, sizeof(*jobs));
    size_t slot_count = 0;
    for (size_t i = 0; i < count; ++i) {
        struct job *j = &jobs[i];
        j->length = read_word(&cursor, end);
        j->capacity = read_word(&cursor, end);
        if ((size_t)(end - cursor) < j->length) errx(1, "truncated packet");
        j->data = cursor;
        cursor += j->length;
        j->first_slot = slot_count;
        slot_count += j->capacity;
    }
    if (cursor != end) errx(1, "bytes after last packet");
    size_t *slots = array(slot_count, sizeof(*slots));
    struct worker *team = array(workers, sizeof(*team));
    for (size_t w = 0; w < workers; ++w)
        team[w] = (struct worker){.jobs = jobs, .slots = slots, .count = count,
            .id = w, .stride = workers, .passes = passes};

    uint64_t start = now_ns();
    for (size_t w = 1; w < workers; ++w) {
        int e = pthread_create(&team[w].thread, NULL, process, &team[w]);
        if (e) errx(1, "pthread_create: %s", strerror(e));
    }
    process(&team[0]);
    for (size_t w = 1; w < workers; ++w) {
        int e = pthread_join(team[w].thread, NULL);
        if (e) errx(1, "pthread_join: %s", strerror(e));
    }
    uint64_t elapsed = now_ns() - start;
    size_t entries = write_index(argv[2], jobs, count, slots);
    free(team);
    free(slots);
    free(jobs);
    free(image);
    if (printf("%" PRIu64 " %zu %zu\n", elapsed, count * passes, entries) < 0 ||
        fclose(stdout)) err(1, "stdout");
    return 0;
}
