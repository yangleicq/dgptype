"""Hatch build hook: bundle the compiled `dgptype-check` binary into a platform wheel.

The binary is taken from `DGPTYPE_CHECK_BINARY` or, by default, from `../lean/.lake/build/bin/` (the
output of `lake build dgptype-check`). When it exists, the wheel ships it as `dgptype/bin/dgptype-check`
and is tagged for the platform the binary supports:

* macOS: `macosx_<minos>_<arch>`, from the binary's minimum OS version (`LC_BUILD_VERSION`);
* Linux: `manylinux_<glibc>_<arch>`, from the newest glibc symbol version the binary references.

Without a binary the wheel stays pure Python, and `dgptype.check` then needs a binary built from
source (or `DGPTYPE_CHECK`). Editable installs never bundle the binary.
"""
from __future__ import annotations

import os
import platform
import re
import subprocess
import sys
from pathlib import Path

from hatchling.builders.hooks.plugin.interface import BuildHookInterface

ROOT = Path(__file__).resolve().parent


def _binary() -> Path | None:
    default = ROOT.parent / "lean" / ".lake" / "build" / "bin" / "dgptype-check"
    path = Path(os.environ.get("DGPTYPE_CHECK_BINARY", default))
    return path if path.is_file() else None


def _macos_tag(binary: Path) -> str:
    out = subprocess.run(["otool", "-l", str(binary)], capture_output=True, text=True, check=True).stdout
    m = re.search(r"cmd LC_BUILD_VERSION.*?minos (\d+)\.(\d+)", out, re.S)
    if not m:
        raise RuntimeError("cannot read the minimum macOS version of the binary")
    major, minor = int(m.group(1)), int(m.group(2))
    if major >= 99:  # Lean's linker records 99.0 unless a deployment target is set
        raise RuntimeError("the binary has no macOS deployment target; "
                           "rebuild it with MACOSX_DEPLOYMENT_TARGET=11.0 lake build dgptype-check")
    if major >= 11:  # since macOS 11, wheel tags use the major version only
        minor = 0
    arch = {"arm64": "arm64", "x86_64": "x86_64"}[platform.machine()]
    return f"macosx_{major}_{minor}_{arch}"


def _linux_tag(binary: Path) -> str:
    out = subprocess.run(["objdump", "-T", str(binary)], capture_output=True, text=True, check=True).stdout
    versions = [tuple(map(int, v)) for v in re.findall(r"GLIBC_(\d+)\.(\d+)", out)]
    major, minor = max(versions, default=(2, 17))
    arch = {"x86_64": "x86_64", "aarch64": "aarch64", "arm64": "aarch64"}[platform.machine()]
    return f"manylinux_{major}_{minor}_{arch}"


class CustomBuildHook(BuildHookInterface):
    def initialize(self, version: str, build_data: dict) -> None:
        if self.target_name != "wheel" or version == "editable":
            return
        binary = _binary()
        if binary is None:
            return
        if sys.platform == "darwin":
            plat = _macos_tag(binary)
        elif sys.platform.startswith("linux"):
            plat = _linux_tag(binary)
        else:
            raise RuntimeError(f"no wheel tag rule for platform {sys.platform}")
        build_data["force_include"][str(binary)] = "dgptype/bin/dgptype-check"
        build_data["pure_python"] = False
        build_data["tag"] = f"py3-none-{plat}"
