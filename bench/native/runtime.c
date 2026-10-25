#include "runtime.h"
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct co_node {
    uint64_t value;
    struct co_node *tail;
};

bool co_branch = true;
static bool fail_allocations;
static bool deny_enabled;
static uint64_t deny_bank, deny_epoch;

static bool decimal(const char *text, uint64_t *out) {
    if (*text < '0' || *text > '9') return false;
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(text, &end, 10);
    if (*end || errno || value > UINT64_MAX) return false;
    *out = value;
    return true;
}

bool co_config(int argc, char **argv) {
    co_branch = true;
    fail_allocations = false;
    deny_enabled = false;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--allocation-fails")) fail_allocations = true;
        else if (!strcmp(argv[i], "--branch-false")) co_branch = false;
        else if (!strcmp(argv[i], "--deny") && !deny_enabled && argc - i >= 3) {
            if (!decimal(argv[i + 1], &deny_bank) || !decimal(argv[i + 2], &deny_epoch))
                return false;
            deny_enabled = true;
            i += 2;
        } else return false;
    }
    return true;
}

void co_init(struct co_row *rows, size_t count) {
    for (size_t i = 0; i < count; i++) rows[i] = (struct co_row){.bank = i};
}

static void push(struct co_node **head, uint64_t value) {
    struct co_node *node = malloc(sizeof *node);
    if (!node) _Exit(70);
    *node = (struct co_node){value, *head};
    *head = node;
}

static void discard(struct co_node **head) {
    while (*head) {
        struct co_node *node = *head;
        *head = node->tail;
        free(node);
    }
}

bool co_allocate(struct co_row *row, uint64_t count) {
    if (fail_allocations || (deny_enabled && row->bank == deny_bank && row->next == deny_epoch))
        return false;
    if (row->next == UINT64_MAX || count > SIZE_MAX / sizeof(uint64_t)) return false;
    uint64_t *cells = count ? calloc((size_t)count, sizeof *cells) : NULL;
    if (count && !cells) return false;
    row->v.owner.cells = cells;
    row->v.owner.length = count;
    row->v.owner.epoch = row->next++;
    return true;
}

void co_release(struct co_row *row) {
    free(row->v.owner.cells);
    push(&row->receipts, row->v.owner.epoch);
    row->v.word = 0;
}

void co_save(struct co_row *row, uint64_t value) {
    push(&row->saved, value);
}

bool co_restore(struct co_row *row, uint64_t *out) {
    struct co_node *node = row->saved;
    if (!node) return false;
    *out = node->value;
    row->saved = node->tail;
    free(node);
    return true;
}

void co_forget_saved(struct co_row *row) {
    discard(&row->saved);
}

struct worker {
    bool (*run)(struct co_row *);
    struct co_row *rows;
    bool result;
};

static void *work(void *arg) {
    struct worker *worker = arg;
    worker->result = worker->run(worker->rows);
    return NULL;
}

bool co_fork(bool (*left)(struct co_row *), bool (*right)(struct co_row *),
             struct co_row *all, size_t cut) {
    struct worker sibling = {right, cut ? all + cut : all, false};
    pthread_t thread;
    bool parallel = !pthread_create(&thread, NULL, work, &sibling);
    bool ok = left(all);
    if (parallel) {
        if (pthread_join(thread, NULL)) _Exit(70);
    } else work(&sibling);
    return ok && sibling.result;
}

static void print_stack(const struct co_node *node) {
    putchar('[');
    while (node) {
        printf("%" PRIu64, node->value);
        node = node->tail;
        if (node) putchar(',');
    }
    putchar(']');
}

void co_report(bool success, struct co_row *rows, size_t count, const unsigned char *word_slots) {
    printf("{\"status\":\"%s\",\"rows\":[", success ? "ok" : "err");
    for (size_t i = 0; i < count; i++) {
        struct co_row *row = &rows[i];
        if (i) putchar(',');
        printf("{\"bank\":%" PRIu64 ",\"next\":%" PRIu64 ",\"word\":", row->bank, row->next);
        if (word_slots[i]) printf("%" PRIu64, row->v.word);
        else fputs("null", stdout);
        fputs(",\"receipts\":", stdout);
        print_stack(row->receipts);
        fputs(",\"saved\":", stdout);
        print_stack(row->saved);
        putchar('}');
        discard(&row->receipts);
        co_forget_saved(row);
    }
    puts("]}");
}
