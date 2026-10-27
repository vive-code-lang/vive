#define _POSIX_C_SOURCE 200809L
#include "journal.h"

#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_registry_session(uint64_t *count);

struct command {
    const char *name;
    unsigned int arguments;
};

static const struct command commands[] = {
    {"collection", 1}, {"insert", 4}, {"update", 4}, {"delete", 2}, {"get", 3},
    {"scan", 3}, {"scan-eq", 5},
};

static bool word(const char *text, uint64_t *result) {
    if (!text || text[0] < '0' || text[0] > '9') return false;
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(text, &end, 10);
    if (*end || errno == ERANGE || value > UINT64_MAX) return false;
    *result = (uint64_t)value;
    return true;
}

static struct word_request current;

static bool read_terminal(struct word_request *request) {
    char *line = NULL;
    size_t capacity = 0;
    *request = (struct word_request){0};
    ssize_t length = getline(&line, &capacity, stdin);
    if (length >= 0) {
        char *rest;
        const char *delimiters = " \t\r\n";
        char *name = memchr(line, '\0', (size_t)length) ? NULL : strtok_r(line, delimiters, &rest);
        request->op = UINT64_MAX;
        for (size_t i = 0; name && i < sizeof(commands) / sizeof(commands[0]); ++i) {
            if (strcmp(name, commands[i].name)) continue;
            unsigned int j = 0;
            while (j < commands[i].arguments && word(strtok_r(NULL, delimiters, &rest), &request->args[j])) ++j;
            if (j == commands[i].arguments && !strtok_r(NULL, delimiters, &rest)) request->op = i + 1;
            break;
        }
    }
    free(line);
    return !ferror(stdin);
}

bool bootstrap_read(uint64_t *op, uint64_t *col, uint64_t *row, uint64_t *a, uint64_t *b, uint64_t *expected) {
    enum journal_step step = journal_read(&current);
    if (step == JOURNAL_FAILED || (step == JOURNAL_TERMINAL && !read_terminal(&current))) return false;
    *op = current.op;
    *col = current.args[0];
    *row = current.args[1];
    *a = current.args[2];
    *b = current.args[3];
    *expected = current.args[4];
    return true;
}

bool bootstrap_write(uint64_t code, uint64_t value, uint64_t present, uint64_t projected) {
    enum journal_step step = journal_answer(&current, code);
    if (step != JOURNAL_TERMINAL) return step == JOURNAL_REPLAY;
    int written;
    switch (code) {
        case 0: written = puts("ok"); break;
        case 1: written = printf("value %" PRIu64 "\n", value); break;
        case 2: written = puts("refused"); break;
        case 4: written = printf("row %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", value, present, projected); break;
        default: written = puts("invalid"); break;
    }
    return written >= 0 && fflush(stdout) == 0;
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--journal")) {
        if (!journal_open(argv[2])) {
            journal_close();
            return 1;
        }
    } else if (argc != 1) {
        fputs("usage: defradb-words [--journal PATH]\n", stderr);
        return 2;
    }
    uint64_t count;
    bool ok = vive_registry_session(&count);
    bool closed = journal_close();
    return ok && closed ? 0 : 1;
}
