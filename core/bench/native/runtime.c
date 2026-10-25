#include "runtime.h"
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct vive_node {
    uint64_t value;
    struct vive_node *tail;
};

bool vive_branch = true;
bool vive_cancel, vive_ack = true, vive_delivered = true, vive_channel_io_ok = true;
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

bool vive_config(int argc, char **argv) {
    vive_branch = true;
    vive_cancel = false;
    vive_ack = true;
    vive_delivered = true;
    vive_channel_io_ok = true;
    fail_allocations = false;
    deny_enabled = false;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--allocation-fails")) fail_allocations = true;
        else if (!strcmp(argv[i], "--branch-false")) vive_branch = false;
        else if (!strcmp(argv[i], "--cancel")) vive_cancel = true;
        else if (!strcmp(argv[i], "--lost-ack")) vive_ack = false;
        else if (!strcmp(argv[i], "--undelivered")) vive_delivered = false;
        else if (!strcmp(argv[i], "--channel-io-error")) vive_channel_io_ok = false;
        else if (!strcmp(argv[i], "--deny") && !deny_enabled && argc - i >= 3) {
            if (!decimal(argv[i + 1], &deny_bank) || !decimal(argv[i + 2], &deny_epoch))
                return false;
            deny_enabled = true;
            i += 2;
        } else return false;
    }
    return true;
}

void vive_init(struct vive_row *rows, size_t count) {
    for (size_t i = 0; i < count; i++) rows[i] = (struct vive_row){.bank = i};
}

static void push(struct vive_node **head, uint64_t value) {
    struct vive_node *node = malloc(sizeof *node);
    if (!node) _Exit(70);
    *node = (struct vive_node){value, *head};
    *head = node;
}

static void discard(struct vive_node **head) {
    while (*head) {
        struct vive_node *node = *head;
        *head = node->tail;
        free(node);
    }
}

bool vive_allocate(struct vive_row *row, uint64_t count) {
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

void vive_release(struct vive_row *row) {
    free(row->v.owner.cells);
    push(&row->receipts, row->v.owner.epoch);
    row->v.word = 0;
}

void vive_save(struct vive_row *row, uint64_t value) {
    push(&row->saved, value);
}

bool vive_restore(struct vive_row *row, uint64_t *out) {
    struct vive_node *node = row->saved;
    if (!node) return false;
    *out = node->value;
    row->saved = node->tail;
    free(node);
    return true;
}

void vive_forget_saved(struct vive_row *row) {
    discard(&row->saved);
}

struct worker {
    bool (*run)(struct vive_row *);
    struct vive_row *rows;
    bool result;
};

static void *work(void *arg) {
    struct worker *worker = arg;
    worker->result = worker->run(worker->rows);
    return NULL;
}

void vive_parallel(void *(*run)(void *), void *left, void *right) {
    pthread_t thread;
    // A sibling can be the only thread able to complete a blocked library call.
    if (pthread_create(&thread, NULL, run, right)) _Exit(70);
    run(left);
    if (pthread_join(thread, NULL)) _Exit(70);
}

bool vive_fork(bool (*left)(struct vive_row *), bool (*right)(struct vive_row *),
             struct vive_row *all, size_t cut) {
    struct worker caller = {left, all, false};
    struct worker sibling = {right, cut ? all + cut : all, false};
    vive_parallel(work, &caller, &sibling);
    return caller.result && sibling.result;
}

static void print_stack(const struct vive_node *node) {
    putchar('[');
    while (node) {
        printf("%" PRIu64, node->value);
        node = node->tail;
        if (node) putchar(',');
    }
    putchar(']');
}

void vive_report_rows(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots) {
    printf("{\"status\":\"%s\",\"rows\":[", success ? "ok" : "err");
    for (size_t i = 0; i < count; i++) {
        struct vive_row *row = &rows[i];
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
        vive_forget_saved(row);
    }
    putchar(']');
}

void vive_report(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots) {
    vive_report_rows(success, rows, count, word_slots);
    puts("}");
}
