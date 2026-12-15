#!/usr/bin/env python3
"""Read RSS for members of one owned process group on macOS or Linux."""
import ctypes
import ctypes.util
import os
from pathlib import Path
import sys

if sys.platform == 'darwin':
    _lib = ctypes.CDLL(ctypes.util.find_library('proc'), use_errno=True)
    _lib.proc_listpids.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_int]
    _lib.proc_listpids.restype = ctypes.c_int
    _lib.proc_pidinfo.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
                                ctypes.c_void_p, ctypes.c_int]
    _lib.proc_pidinfo.restype = ctypes.c_int

    class ShortInfo(ctypes.Structure):
        _fields_ = [('pid', ctypes.c_uint32), ('parent', ctypes.c_uint32),
                    ('group', ctypes.c_uint32), ('status', ctypes.c_uint32),
                    ('command', ctypes.c_char * 16), ('rest', ctypes.c_uint32 * 8)]

    class TaskInfo(ctypes.Structure):
        # proc_taskinfo, from the public libproc API: six uint64 fields, twelve int32 fields.
        _fields_ = [('virtual', ctypes.c_uint64), ('resident', ctypes.c_uint64),
                    ('times', ctypes.c_uint64 * 4), ('counters', ctypes.c_int32 * 12)]


def members(group):
    if sys.platform == 'darwin':
        ctypes.set_errno(0)
        needed = _lib.proc_listpids(2, group, None, 0)  # PROC_PGRP_ONLY
        if needed < 0 or (needed == 0 and ctypes.get_errno()):
            raise OSError(ctypes.get_errno(), 'proc_listpids')
        while True:
            buf = (ctypes.c_int * (needed // 4 + 128))()
            size = ctypes.sizeof(buf)
            ctypes.set_errno(0)
            used = _lib.proc_listpids(2, group, buf, size)
            if used < 0 or (used == 0 and ctypes.get_errno()):
                raise OSError(ctypes.get_errno(), 'proc_listpids')
            if used < size:
                return [pid for pid in buf[:used // 4] if pid > 0]
            needed = size * 2
    if sys.platform.startswith('linux'):
        result = []
        for p in Path('/proc').iterdir():
            if not p.name.isdecimal():
                continue
            try:
                fields = (p / 'stat').read_text().rsplit(')', 1)[1].split()
                if int(fields[2]) == group and fields[0] != 'Z':
                    result.append(int(p.name))
            except (FileNotFoundError, ProcessLookupError):
                continue
        return result
    raise RuntimeError('RSS accounting supports macOS and Linux only')


def owned(group):
    result = []
    for pid in members(group):
        if sys.platform == 'darwin':
            info = ShortInfo()
            ctypes.set_errno(0)
            ninfo = _lib.proc_pidinfo(pid, 13, 0, ctypes.byref(info), ctypes.sizeof(info))
            if ninfo == ctypes.sizeof(info) and (info.group != group or info.status == 5 or info.rest[0] & 4):
                continue
            task = TaskInfo()
            ctypes.set_errno(0)
            n = _lib.proc_pidinfo(pid, 4, 0, ctypes.byref(task), ctypes.sizeof(task))
            if n == ctypes.sizeof(task):
                result.append((pid, task.resident))
            else:
                if ctypes.get_errno() == 3:  # ESRCH: no live task remains (possibly awaiting reap).
                    continue
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    continue
                # Fail closed for an unreadable live member, while retaining its PID for cleanup.
                result.append((pid, 1 << 60))
        else:
            try:
                pages = int(Path(f'/proc/{pid}/statm').read_text().split()[1])
                result.append((pid, pages * os.sysconf('SC_PAGE_SIZE')))
            except (FileNotFoundError, ProcessLookupError):
                continue
    return result
