/* Fixed-width Win32 declarations used only by the console fixture. */
#ifndef FFTOOLS_FIXTURE_WINDOWS_H
#define FFTOOLS_FIXTURE_WINDOWS_H
#include <stdint.h>
typedef uint32_t DWORD;
typedef int BOOL;
typedef void *HANDLE;
#define WINAPI
typedef BOOL (WINAPI *PHANDLER_ROUTINE)(DWORD);
#define CTRL_C_EVENT 0
#define CTRL_BREAK_EVENT 1
#define CTRL_CLOSE_EVENT 2
#define CTRL_LOGOFF_EVENT 5
#define CTRL_SHUTDOWN_EVENT 6
#define STD_INPUT_HANDLE ((DWORD)-10)
#define TRUE 1
#define FALSE 0
BOOL SetConsoleCtrlHandler(PHANDLER_ROUTINE, BOOL);
HANDLE GetStdHandle(DWORD);
BOOL GetConsoleMode(HANDLE, DWORD *);
BOOL PeekNamedPipe(HANDLE, void *, DWORD, DWORD *, DWORD *, DWORD *);
void Sleep(DWORD);
#endif
