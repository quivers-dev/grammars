"""Locate the same grammar modules in the development workspace and a locked checkout."""

from pathlib import Path

from quivers.packages.workspace import Workspace, package_build


def module_roots(name: str) -> tuple[Path, ...]:
    """Read the package's own dependency graph for the generated test inputs.

    Parameters
    ----------
    name : str
        The package whose checks need the roots.

    Returns
    -------
    tuple[Path, ...]
        The module root of the package, then the module roots of its resolved
        dependencies other than the builtin ones.
    """
    directory = Path(__file__).resolve().parents[1]
    if not (directory / "qvr.toml").is_file():
        directory = directory.parent / "packages" / name
    resolution = package_build(Workspace(directory))
    assert resolution.root.name == name
    return (
        resolution.root.module_root(),
        *(p.module_root() for p in resolution.packages if p.source != "builtin"),
    )
