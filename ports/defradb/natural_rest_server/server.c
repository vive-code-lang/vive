// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "../natural_collection_metadata/metadata.h"
#include "../natural_http/http.h"
#include "../natural_json/document.h"
#include "../natural_json_output/document.h"
#include "../natural_rest/reply.h"

#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

bool vive_rest_schema(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);

struct schema {
    uint8_t sdl[4097], bind[129], name[31];
    size_t sdl_size, bind_size, name_size;
};

struct backend {
    pid_t pid;
    FILE *input, *output;
};

struct reply {
    uint8_t data[NATURAL_COLLECTION_METADATA_BYTES];
    uint64_t status, size;
};

struct frame {
    uint8_t data[255];
    size_t size;
};

static volatile sig_atomic_t listener = -1;
static volatile sig_atomic_t stopping;

static void stop(int signal_number) {
    (void)signal_number;
    stopping = 1;
    if (listener >= 0) {
        close(listener);
        listener = -1;
    }
}

static bool read_schema(const char *path, struct schema *schema) {
    FILE *file = fopen(path, "rb");
    if (!file) return false;
    uint8_t records[1024], work[465];
    schema->sdl_size = fread(schema->sdl, 1, sizeof(schema->sdl), file);
    bool ok = !ferror(file) && schema->sdl_size < sizeof(schema->sdl);
    if (fclose(file) || !ok) return false;
    uint64_t bound, start, width;
    if (!vive_rest_schema(schema->sdl, schema->sdl_size, schema->bind, sizeof(schema->bind),
            records, sizeof(records), work, sizeof(work), &bound, &start, &width)) return false;
    memcpy(schema->name, schema->sdl + start, width);
    schema->name_size = width;
    schema->bind_size = bound;
    return true;
}

static bool close_backend(struct backend *child) {
    if (child->input) fclose(child->input);
    if (child->output) fclose(child->output);
    int status;
    pid_t pid;
    do { pid = waitpid(child->pid, &status, 0); } while (pid < 0 && errno == EINTR);
    return pid == child->pid && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

static bool start_backend(struct backend *child, const char *exe, const char *path) {
    int input[2], output[2];
    if (pipe(input) < 0) return false;
    if (pipe(output) < 0) { close(input[0]); close(input[1]); return false; }
    child->pid = fork();
    if (child->pid == 0) {
        close(input[1]); close(output[0]);
        if (dup2(input[0], STDIN_FILENO) < 0 || dup2(output[1], STDOUT_FILENO) < 0) _exit(126);
        close(input[0]); close(output[1]);
        execl(exe, exe, "--canonical", path, (char *)NULL);
        perror(exe);
        _exit(127);
    }
    close(input[0]); close(output[1]);
    if (child->pid < 0) { close(input[1]); close(output[0]); return false; }
    child->input = fdopen(input[1], "wb");
    child->output = fdopen(output[0], "rb");
    if (child->input && child->output) return true;
    if (!child->input) close(input[1]);
    if (!child->output) close(output[0]);
    close_backend(child);
    return false;
}

static bool exchange(struct backend *child, const uint8_t *request, size_t length,
                     struct frame *response) {
    if (fwrite(request, 1, length, child->input) != length || fflush(child->input)) return false;
    int width = fgetc(child->output);
    if (width < 2 || fread(response->data, 1, (size_t)width, child->output) != (size_t)width)
        return false;
    response->size = (size_t)width;
    return true;
}

static bool bind_backend(struct backend *child, const struct schema *schema) {
    const uint8_t query[] = {2, 1, 30};
    struct frame ack;
    if (!exchange(child, query, sizeof(query), &ack)) return false;
    if (ack.data[0] != 0) return false;
    if (ack.data[1] == 0)
        return ack.size == schema->bind_size + 1 &&
               memcmp(ack.data + 2, schema->bind + 1, schema->bind_size - 1) == 0;
    if (ack.size != 2 || ack.data[1] != 7) return false;
    return exchange(child, schema->bind, schema->bind_size, &ack) &&
           ack.size == 10 && ack.data[0] == 0 && ack.data[1] == 0;
}

// A missing head returns the original reason-7 frame. A present head supplies
// the binary CID for the checked historical read, including its reason bytes.
static bool current_view(struct backend *child, const uint8_t *doc, bool inclusive,
                         struct frame *view) {
    uint8_t command[80] = {42, 1, 28};
    memcpy(command + 3, doc, 40);
    if (!exchange(child, command, 43, view)) return false;
    if (view->size == 2 && view->data[0] == 0 && view->data[1] == 7) return true;
    if (view->size != 105 || view->data[0] != 0 || view->data[1] != 0) return false;
    command[0] = 79;
    command[2] = 29;
    memcpy(command + 43, view->data + 10, 36);
    command[79] = inclusive;
    return exchange(child, command, sizeof(command), view) &&
           view->data[0] == 0 && view->data[1] == 0;
}

static bool reject(enum rest_reject_kind kind, const uint8_t *body, size_t size,
                   struct reply *reply) {
    return vive_rest_reject(kind, body, size, reply->data, sizeof(reply->data),
                            &reply->status, &reply->size);
}

static bool document_request(struct backend *child, const struct schema *schema,
                             const struct natural_http_stock_request *stock,
                             const uint8_t *wire, struct reply *reply) {
    const struct natural_http_request *request = &stock->request;
    if (request->method == NATURAL_HTTP_COLLECTION_LOOKUP ||
        request->method == NATURAL_HTTP_COLLECTION_LOOKUP_EMPTY) {
        uint8_t work[NATURAL_COLLECTION_METADATA_WORK];
        return vive_natural_collection_metadata(schema->sdl, schema->sdl_size,
            wire + stock->selector_at, stock->selector_len, stock->selector_at != 0,
            reply->data, sizeof(reply->data), work, sizeof(work), &reply->status, &reply->size);
    }
    const uint8_t *doc = wire + request->doc_at, *body = wire + request->body_at;
    if (request->method == NATURAL_HTTP_COLLECTION_NOT_FOUND)
        return reject(REST_NO_COLLECTION, body, request->body_len, reply);

    struct frame prior = {.size = 0}, ack;
    if (request->method == NATURAL_HTTP_GET) {
        if (!current_view(child, doc, true, &prior)) return false;
        return vive_rest_document_json_with_visibility(schema->bind + 3, schema->bind_size - 3,
            doc, request->doc_len, prior.data + 2, prior.size - 2, stock->show_deleted,
            reply->data, sizeof(reply->data), &reply->status, &reply->size);
    }

    uint8_t command[178], work[REST_MUTATION_WORK];
    uint64_t length;
    if (request->method == NATURAL_HTTP_DELETE) {
        command[0] = 42; command[1] = 1; command[2] = 25;
        memcpy(command + 3, doc, 40);
        length = 43;
    } else if (!vive_natural_json_command(schema->bind, schema->bind_size,
            doc, request->doc_len, body, request->body_len, work, sizeof(work),
            command, sizeof(command), &length)) {
        return reject(REST_BAD_JSON, body, request->body_len, reply);
    }
    if (request->method != NATURAL_HTTP_POST && !current_view(child, doc, true, &prior))
        return false;
    if (!exchange(child, command, length, &ack)) return false;
    return vive_rest_mutation_reply(request->method, schema->bind, schema->bind_size,
        command, length, ack.data, ack.size, prior.data, prior.size, doc, request->doc_len,
        work, sizeof(work), reply->data, sizeof(reply->data), &reply->status, &reply->size);
}

static bool serve_connection(int fd, struct backend *child, const struct schema *schema) {
    enum { DEADLINE_MS = 5000 };
    uint8_t wire[NATURAL_HTTP_REQUEST_MAX];
    struct natural_http_stock_request request;
    struct reply reply;
    ssize_t received = natural_http_receive_stock(fd, schema->name, schema->name_size, wire,
                                                  sizeof(wire), &request, DEADLINE_MS);
    bool ok = received < 0 ? reject(REST_BAD_REQUEST, NULL, 0, &reply)
                           : document_request(child, schema, &request, wire, &reply);
    if (!ok && !reject(REST_INTERNAL, NULL, 0, &reply)) return false;
    uint64_t written;
    if (!vive_natural_http_response(reply.status, reply.data, reply.size,
                                    wire, sizeof(wire), &written)) return false;
    // The writer may already have committed when a disconnected caller misses its reply.
    natural_http_send(fd, wire, written, DEADLINE_MS);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 5 || !argv[4][0] || strspn(argv[4], "0123456789") != strlen(argv[4])) {
        fprintf(stderr, "usage: %s SDL_FILE STORE TYPED_CLIENT PORT\n", argv[0]);
        return 2;
    }
    unsigned long port = strtoul(argv[4], NULL, 10);
    if (port > UINT16_MAX) return 2;
    struct schema schema;
    if (!read_schema(argv[1], &schema)) { fputs("unsupported scalar SDL\n", stderr); return 1; }
    uint16_t actual_port;
    listener = natural_http_listen((uint16_t)port, &actual_port);
    if (listener < 0) { perror("loopback listener"); return 1; }
    struct backend child = {0};
    signal(SIGPIPE, SIG_IGN);
    if (!start_backend(&child, argv[3], argv[2])) {
        perror("canonical client");
        close(listener);
        return 1;
    }
    bool ok = bind_backend(&child, &schema);
    if (ok) {
        struct sigaction action = {.sa_handler = stop};
        sigemptyset(&action.sa_mask);
        sigaction(SIGINT, &action, NULL);
        sigaction(SIGTERM, &action, NULL);
        printf("http://127.0.0.1:%u\n", (unsigned)actual_port);
        fflush(stdout);
        while (!stopping && ok) {
            int fd = natural_http_accept(listener);
            if (fd < 0) { ok = stopping != 0; break; }
            ok = serve_connection(fd, &child, &schema);
            close(fd);
        }
    } else {
        fputs("canonical store unavailable or its SDL binding differs\n", stderr);
    }
    if (listener >= 0) close(listener);
    bool closed = close_backend(&child);
    return ok && closed ? 0 : 1;
}
