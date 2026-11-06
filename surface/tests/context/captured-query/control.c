/* Protocol stand-in, never a Core checker or provider implementation. */
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#ifndef QUERY_STAMP
#define QUERY_STAMP "captured-A"
#endif
int main(int argc, char **argv) {
  if (argc != 3 || strcmp(argv[1], "--snapshot")) return 2;
  if (getenv("LD_PRELOAD") || getenv("LD_LIBRARY_PATH") || getenv("LAKE") ||
      getenv("LEAN_PATH") || !getenv("LC_ALL") || strcmp(getenv("LC_ALL"), "C") ||
      !getenv("TZ") || strcmp(getenv("TZ"), "UTC")) return 90;
  FILE *input = fopen(argv[2], "rb");
  if (!input) return 1;
  char mode[32] = {0};
  if (!fgets(mode, sizeof(mode), input)) { fclose(input); return 1; }
  fclose(input);
  mode[strcspn(mode, "\r\n")] = 0;
  if (!strcmp(mode, "exit65")) return 65;
  if (!strcmp(mode, "exit1")) return 1;
  if (!strcmp(mode, "exit2")) return 2;
  if (!strcmp(mode, "signal")) { raise(SIGTERM); return 99; }
  if (!strcmp(mode, "timeout")) sleep(30);
  if (!strcmp(mode, "orphan")) {
    pid_t child = fork();
    if (child < 0) return 1;
    if (child > 0) return 0;
    char path[4096];
    if (snprintf(path, sizeof(path), "%s.child", argv[2]) >= (int)sizeof(path)) return 1;
    FILE *record = fopen(path, "wb");
    if (!record) return 1;
    fprintf(record, "%ld\n", (long)getpid()); fclose(record);
    sleep(30); return 0; /* retain inherited pipes after leader exit */
  }
  if (!strcmp(mode, "stdout")) { for (int i=0;i<4096;i++) putchar('x'); return 0; }
  if (!strcmp(mode, "stderr")) { for (int i=0;i<4096;i++) fputc('x', stderr); return 0; }
  if (!strcmp(mode, "duplicate")) { puts("{\"x\":1,\"x\":2}"); return 0; }
  if (!strcmp(mode, "trailing")) { puts("{}{}"); return 0; }
  if (!strcmp(mode, "badutf8")) { putchar(255); return 0; }
  if (!strcmp(mode, "infinite")) { puts("{\"x\":1e9999}"); return 0; }
  if (strcmp(mode, "ok")) return 2;
  printf("{\"stamp\":\"%s\"}\n", QUERY_STAMP);
  return 0;
}
