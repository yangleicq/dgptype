# dgptype artifact. Build from the repository root:
#   docker build -f artifact/Dockerfile -t dgptype-artifact .
# Works natively on linux/amd64 and linux/arm64 (elan and uv fetch the matching binaries).
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive \
    ELAN_HOME=/opt/elan \
    UV_PYTHON_INSTALL_DIR=/opt/uv-python \
    UV_PYTHON_PREFERENCE=only-managed \
    UV_LINK_MODE=copy \
    PATH=/opt/elan/bin:/root/.local/bin:/usr/local/bin:/usr/bin:/bin

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git build-essential xz-utils \
 && rm -rf /var/lib/apt/lists/*

# Lean toolchain manager (toolchain itself is installed from lean-toolchain below) and uv.
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none \
 && curl -LsSf https://astral.sh/uv/install.sh | env UV_INSTALL_DIR=/usr/local/bin UV_NO_MODIFY_PATH=1 sh

WORKDIR /artifact

# ---- Lean project: heavy layers first so Python/eval edits never invalidate them -------------
COPY lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json lean/
RUN cd lean \
 && elan toolchain install "$(cat lean-toolchain)" \
 && elan default "$(cat lean-toolchain)" \
 && lake exe cache get          # prebuilt Mathlib .olean files (fetches the pinned Mathlib sources)

COPY lean/ lean/
RUN cd lean && lake build       # DGPType library (all proofs) + dgptype-check executable

# ---- Python package ---------------------------------------------------------------------------
RUN uv python install 3.12
COPY python/ python/
RUN cd python && uv sync --frozen

# ---- Evaluation scripts and driver ------------------------------------------------------------
COPY eval/ eval/
COPY artifact/reproduce.sh /artifact/reproduce.sh
RUN chmod +x /artifact/reproduce.sh

CMD ["./reproduce.sh"]
