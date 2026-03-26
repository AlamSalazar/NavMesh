"""Navegacion sobre SVG usando grafo + algoritmo A*."""

from __future__ import annotations

import argparse
import heapq
import math
import os
import re
import shutil
import subprocess
import sys
from typing import Dict, List, Set, Tuple
import xml.etree.ElementTree as ET


Node = Dict[str, float | str]
Nodes = Dict[str, Node]
RawEdge = Tuple[str, str]
Graph = Dict[str, List[Tuple[str, float]]]
SVGFile = "Mapa4.svg"
JUNCTION_PREFIX = "__path_junction__"

def _local_name(tag: str) -> str:
   """Regresa el nombre local del tag, sin namespace."""
   if "}" in tag:
      return tag.split("}", 1)[1]
   return tag


def _svg_namespace(root: ET.Element) -> str:
   """Obtiene el namespace del SVG, si existe."""
   if root.tag.startswith("{") and "}" in root.tag:
      return root.tag[1:].split("}", 1)[0]
   return ""


def _distance(a: Node, b: Node) -> float:
   """Distancia euclidiana entre dos nodos."""
   return math.hypot(float(a["x"]) - float(b["x"]), float(a["y"]) - float(b["y"]))


def _distance_xy(a: Tuple[float, float], b: Tuple[float, float]) -> float:
   return math.hypot(a[0] - b[0], a[1] - b[1])


def _parse_transform_translate(transform_value: str | None) -> Tuple[float, float]:
   """Soporta transformaciones translate(x[,y]) simples para ubicar puntos."""
   if not transform_value:
      return 0.0, 0.0

   tx, ty = 0.0, 0.0
   for match in re.finditer(r"translate\s*\(([^)]*)\)", transform_value):
      raw = match.group(1).replace(",", " ").split()
      if not raw:
         continue
      try:
         tx += float(raw[0])
         ty += float(raw[1]) if len(raw) > 1 else 0.0
      except ValueError:
         continue
   return tx, ty


def _extract_path_endpoints(d_attr: str) -> Tuple[Tuple[float, float], Tuple[float, float]] | None:
   """Extrae punto inicial y final de un path SVG segun su atributo d."""
   tokens = re.findall(r"[A-Za-z]|[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?", d_attr)
   if not tokens:
      return None

   idx = 0
   cmd = ""
   x = y = 0.0
   start_point: Tuple[float, float] | None = None
   current: Tuple[float, float] = (0.0, 0.0)

   def has_number() -> bool:
      return idx < len(tokens) and re.fullmatch(r"[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?", tokens[idx]) is not None

   while idx < len(tokens):
      token = tokens[idx]
      if token.isalpha():
         cmd = token
         idx += 1
      elif not cmd:
         return None

      if cmd in ("M", "m"):
         first = True
         while has_number() and idx + 1 < len(tokens):
            nx = float(tokens[idx])
            ny = float(tokens[idx + 1])
            idx += 2
            if cmd == "m":
               x += nx
               y += ny
            else:
               x, y = nx, ny
            current = (x, y)
            if start_point is None:
               start_point = current
            if first:
               first = False
         continue

      if cmd in ("L", "l"):
         while has_number() and idx + 1 < len(tokens):
            nx = float(tokens[idx])
            ny = float(tokens[idx + 1])
            idx += 2
            if cmd == "l":
               x += nx
               y += ny
            else:
               x, y = nx, ny
            current = (x, y)
         continue

      if cmd in ("H", "h"):
         while has_number():
            nx = float(tokens[idx])
            idx += 1
            x = x + nx if cmd == "h" else nx
            current = (x, y)
         continue

      if cmd in ("V", "v"):
         while has_number():
            ny = float(tokens[idx])
            idx += 1
            y = y + ny if cmd == "v" else ny
            current = (x, y)
         continue

      if cmd in ("C", "c"):
         while has_number() and idx + 5 < len(tokens):
            x1 = float(tokens[idx])
            y1 = float(tokens[idx + 1])
            x2 = float(tokens[idx + 2])
            y2 = float(tokens[idx + 3])
            x3 = float(tokens[idx + 4])
            y3 = float(tokens[idx + 5])
            idx += 6
            if cmd == "c":
               x += x3
               y += y3
            else:
               x, y = x3, y3
            _ = (x1, y1, x2, y2)
            current = (x, y)
         continue

      if cmd in ("S", "s", "Q", "q"):
         step = 4
         while has_number() and idx + (step - 1) < len(tokens):
            x2 = float(tokens[idx + 2])
            y2 = float(tokens[idx + 3])
            idx += step
            if cmd in ("s", "q"):
               x += x2
               y += y2
            else:
               x, y = x2, y2
            current = (x, y)
         continue

      if cmd in ("T", "t"):
         while has_number() and idx + 1 < len(tokens):
            nx = float(tokens[idx])
            ny = float(tokens[idx + 1])
            idx += 2
            if cmd == "t":
               x += nx
               y += ny
            else:
               x, y = nx, ny
            current = (x, y)
         continue

      if cmd in ("A", "a"):
         while has_number() and idx + 6 < len(tokens):
            x2 = float(tokens[idx + 5])
            y2 = float(tokens[idx + 6])
            idx += 7
            if cmd == "a":
               x += x2
               y += y2
            else:
               x, y = x2, y2
            current = (x, y)
         continue

      if cmd in ("Z", "z"):
         if start_point is not None:
            current = start_point
         continue

      idx += 1

   if start_point is None:
      return None
   return start_point, current


def _extract_path_segments(tree: ET.ElementTree) -> List[Tuple[Tuple[float, float], Tuple[float, float]]]:
   """Extrae segmentos inicio-fin desde todos los elementos <path>."""
   root = tree.getroot()
   segments: List[Tuple[Tuple[float, float], Tuple[float, float]]] = []

   for element in root.iter():
      if _local_name(element.tag) != "path":
         continue

      d_attr = element.attrib.get("d")
      if not d_attr:
         continue

      endpoints = _extract_path_endpoints(d_attr)
      if not endpoints:
         continue

      (sx, sy), (ex, ey) = endpoints
      tx, ty = _parse_transform_translate(element.attrib.get("transform"))
      start = (sx + tx, sy + ty)
      end = (ex + tx, ey + ty)
      segments.append((start, end))

   return segments


def build_path_network(
   tree: ET.ElementTree,
   base_nodes: Nodes,
   attach_max_distance: float = 24.0,
   junction_merge_distance: float = 1.0,
) -> Tuple[Nodes, List[RawEdge]]:
   """Construye red desde <path>: cruces (virtuales) + conexiones de nodos circle a la red."""
   segments = _extract_path_segments(tree)
   if not segments:
      return base_nodes, []

   all_nodes: Nodes = {node_id: dict(node_data) for node_id, node_data in base_nodes.items()}
   junction_points: List[Tuple[float, float]] = []
   junction_ids: List[str] = []
   edges: List[RawEdge] = []
   seen: Set[Tuple[str, str]] = set()

   def register_junction(point: Tuple[float, float]) -> str:
      for i, existing in enumerate(junction_points):
         if _distance_xy(point, existing) <= junction_merge_distance:
            return junction_ids[i]

      new_id = f"{JUNCTION_PREFIX}{len(junction_ids) + 1}"
      junction_points.append(point)
      junction_ids.append(new_id)
      all_nodes[new_id] = {"id": new_id, "x": point[0], "y": point[1], "label": new_id}
      return new_id

   for start, end in segments:
      from_id = register_junction(start)
      to_id = register_junction(end)
      if from_id == to_id:
         continue
      edge_key = tuple(sorted((from_id, to_id)))
      if edge_key in seen:
         continue
      seen.add(edge_key)
      edges.append((edge_key[0], edge_key[1]))

   def nearest_junction(point: Tuple[float, float]) -> str | None:
      nearest_id = None
      nearest_dist = math.inf
      for junction_id in junction_ids:
         node_data = all_nodes[junction_id]
         d = _distance_xy(point, (float(node_data["x"]), float(node_data["y"])))
         if d < nearest_dist:
            nearest_dist = d
            nearest_id = junction_id
      if nearest_dist <= attach_max_distance:
         return nearest_id
      return None

   for node_id, node_data in base_nodes.items():
      circle_point = (float(node_data["x"]), float(node_data["y"]))
      junction_id = nearest_junction(circle_point)
      if not junction_id:
         continue
      edge_key = tuple(sorted((node_id, junction_id)))
      if edge_key in seen:
         continue
      seen.add(edge_key)
      edges.append((edge_key[0], edge_key[1]))

   return all_nodes, edges


def parse_svg(file_path: str) -> Tuple[Nodes, List[RawEdge], ET.ElementTree]:
   """Parsea el SVG y extrae nodos (<circle>) y conexiones (<line>)."""
   try:
      tree = ET.parse(file_path)
   except ET.ParseError as exc:
      raise ValueError(f"SVG invalido: {exc}") from exc
   except FileNotFoundError as exc:
      raise ValueError(f"No se encontro el archivo SVG: {file_path}") from exc

   root = tree.getroot()
   nodes: Nodes = {}
   edges: List[RawEdge] = []

   for element in root.iter():
      if _local_name(element.tag) != "circle":
         continue

      node_id = element.attrib.get("id")
      cx = element.attrib.get("cx")
      cy = element.attrib.get("cy")

      if not node_id or cx is None or cy is None:
         continue

      try:
         x = float(cx)
         y = float(cy)
      except ValueError:
         continue

      tx, ty = _parse_transform_translate(element.attrib.get("transform"))
      x += tx
      y += ty

      label = (
         element.attrib.get("{http://www.inkscape.org/namespaces/inkscape}label")
         or node_id
      )
      nodes[node_id] = {"id": node_id, "x": x, "y": y, "label": label}

   for element in root.iter():
      if _local_name(element.tag) != "line":
         continue

      from_id = element.attrib.get("data-from")
      to_id = element.attrib.get("data-to")
      if from_id and to_id:
         edges.append((from_id, to_id))

   if not nodes:
      raise ValueError("No se encontraron nodos <circle> validos en el SVG.")

   return nodes, edges, tree


def build_graph(nodes: Nodes, edges: List[RawEdge]) -> Tuple[Graph, List[Tuple[str, str, float]]]:
   """Construye lista de adyacencia y calcula pesos de aristas."""
   graph: Graph = {node_id: [] for node_id in nodes}
   weighted_edges: List[Tuple[str, str, float]] = []
   seen = set()

   for from_id, to_id in edges:
      if from_id not in nodes or to_id not in nodes:
         raise ValueError(
            f"Conexion invalida en SVG: '{from_id}' -> '{to_id}' (nodo inexistente)."
         )

      edge_key = tuple(sorted((from_id, to_id)))
      if edge_key in seen:
         continue
      seen.add(edge_key)

      weight = _distance(nodes[from_id], nodes[to_id])
      graph[from_id].append((to_id, weight))
      graph[to_id].append((from_id, weight))
      weighted_edges.append((from_id, to_id, weight))

   return graph, weighted_edges


def generate_edges_from_proximity(nodes: Nodes, k_neighbors: int = 2) -> List[RawEdge]:
   """Fallback: genera aristas por vecinos mas cercanos cuando no hay paths utiles."""
   node_ids = list(nodes.keys())
   if len(node_ids) < 2:
      return []

   k_neighbors = max(1, min(k_neighbors, len(node_ids) - 1))
   seen: Set[Tuple[str, str]] = set()
   edges: List[RawEdge] = []

   for node_id in node_ids:
      distances: List[Tuple[float, str]] = []
      for other_id in node_ids:
         if node_id == other_id:
            continue
         distances.append((_distance(nodes[node_id], nodes[other_id]), other_id))
      distances.sort(key=lambda item: item[0])

      for _, neighbor_id in distances[:k_neighbors]:
         edge_key = tuple(sorted((node_id, neighbor_id)))
         if edge_key in seen:
            continue
         seen.add(edge_key)
         edges.append((edge_key[0], edge_key[1]))

   return edges


def heuristic(node1: Node, node2: Node) -> float:
   """Heuristica de A*: distancia euclidiana."""
   return _distance(node1, node2)


def _reconstruct_path(came_from: Dict[str, str], current: str) -> List[str]:
   path = [current]
   while current in came_from:
      current = came_from[current]
      path.append(current)
   path.reverse()
   return path


def a_star(graph: Graph, nodes: Nodes, start: str, goal: str) -> Tuple[List[str], float]:
   """Encuentra la ruta mas corta entre start y goal usando A*."""
   if start not in nodes:
      raise ValueError(f"Nodo origen no encontrado: {start}")
   if goal not in nodes:
      raise ValueError(f"Nodo destino no encontrado: {goal}")

   open_heap: List[Tuple[float, str]] = [(0.0, start)]
   came_from: Dict[str, str] = {}
   g_score: Dict[str, float] = {node_id: math.inf for node_id in nodes}
   g_score[start] = 0.0
   f_score: Dict[str, float] = {node_id: math.inf for node_id in nodes}
   f_score[start] = heuristic(nodes[start], nodes[goal])
   closed = set()

   while open_heap:
      _, current = heapq.heappop(open_heap)
      if current in closed:
         continue
      if current == goal:
         path = _reconstruct_path(came_from, current)
         return path, g_score[goal]

      closed.add(current)

      for neighbor, weight in graph.get(current, []):
         tentative_g = g_score[current] + weight
         if tentative_g < g_score[neighbor]:
            came_from[neighbor] = current
            g_score[neighbor] = tentative_g
            f_score[neighbor] = tentative_g + heuristic(nodes[neighbor], nodes[goal])
            heapq.heappush(open_heap, (f_score[neighbor], neighbor))

   raise ValueError(f"No existe ruta entre '{start}' y '{goal}'.")


def draw_path_on_svg(
   tree: ET.ElementTree,
   path: List[str],
   nodes: Nodes,
   output_file: str,
   stroke_color: str = "#ff00ff",
   stroke_width: float = 2.5,
) -> None:
   """Dibuja la ruta encontrada como <polyline> y guarda un nuevo SVG."""
   if len(path) < 2:
      raise ValueError("La ruta debe tener al menos dos nodos para dibujarse.")

   root = tree.getroot()
   namespace = _svg_namespace(root)

   points = " ".join(f"{nodes[node_id]['x']},{nodes[node_id]['y']}" for node_id in path)

   polyline_tag = f"{{{namespace}}}polyline" if namespace else "polyline"
   polyline = ET.Element(polyline_tag)
   polyline.set("points", points)
   polyline.set("fill", "none")
   polyline.set("stroke", stroke_color)
   polyline.set("stroke-width", str(stroke_width))
   polyline.set("stroke-linecap", "round")
   polyline.set("stroke-linejoin", "round")

   # Inserta la ruta en la misma capa que contiene los nodos para respetar transformaciones.
   target_container = root
   for element in root.iter():
      if _local_name(element.tag) != "g":
         continue
      has_circle = any(_local_name(child.tag) == "circle" for child in element.iter())
      if has_circle:
         target_container = element
         break

   target_container.append(polyline)

   if namespace:
      ET.register_namespace("", namespace)
   tree.write(output_file, encoding="utf-8", xml_declaration=True)


def export_svg_to_png(svg_file: str, png_file: str) -> None:
   """Exporta SVG a PNG usando Inkscape o cairosvg."""
   inkscape = shutil.which("inkscape")
   if inkscape:
      try:
         subprocess.run(
            [inkscape, svg_file, "--export-type=png", f"--export-filename={png_file}"],
            check=True,
            capture_output=True,
            text=True,
         )
         return
      except subprocess.CalledProcessError:
         pass

   script_dir = os.path.dirname(os.path.abspath(__file__))
   local_venv_python = os.path.join(script_dir, ".venv", "bin", "python")
   if os.path.exists(local_venv_python):
      try:
         subprocess.run(
            [local_venv_python, "-m", "cairosvg", svg_file, "-o", png_file],
            check=True,
            capture_output=True,
            text=True,
         )
         return
      except subprocess.CalledProcessError:
         pass

   try:
      subprocess.run(
         [sys.executable, "-m", "cairosvg", svg_file, "-o", png_file],
         check=True,
         capture_output=True,
         text=True,
      )
      return
   except subprocess.CalledProcessError as exc:
      raise ValueError(
         "No se pudo exportar PNG automaticamente. "
         "Verifica Inkscape/cairosvg en tu entorno."
      ) from exc


def _print_available_nodes(nodes: Nodes) -> None:
   print("Nodos disponibles:")
   for node_id, data in nodes.items():
      if node_id.startswith(JUNCTION_PREFIX):
         continue
      label = data.get("label", node_id)
      print(f"- id={node_id} | label={label}")


def _resolve_node_input(raw_value: str, nodes: Nodes) -> str:
   """Acepta id exacto o label (sin distinguir mayusculas)."""
   value = raw_value.strip()
   if value in nodes and not value.startswith(JUNCTION_PREFIX):
      return value

   lowered = value.casefold()
   for node_id, data in nodes.items():
      if node_id.startswith(JUNCTION_PREFIX):
         continue
      label = str(data.get("label", "")).casefold()
      if lowered == label:
         return node_id

   raise ValueError(
      f"Nodo no valido: '{raw_value}'. Usa un id o label existente."
   )


def _choose_node(prompt: str, nodes: Nodes) -> str:
   while True:
      raw = input(prompt).strip()
      try:
         return _resolve_node_input(raw, nodes)
      except ValueError:
         print("Nodo no valido. Intenta de nuevo con id o label.")


def main() -> None:
   parser = argparse.ArgumentParser(description="Navegacion SVG con A*.")
   parser.add_argument("svg_file", nargs="?", default=SVGFile, help="Ruta al archivo SVG")
   parser.add_argument("--start", help="ID o label del nodo origen")
   parser.add_argument("--goal", help="ID o label del nodo destino")
   parser.add_argument(
      "--path-attach-distance",
      type=float,
      default=18.0,
      help="Distancia maxima para asociar extremos de path con nodos circle",
   )
   parser.add_argument(
      "--auto-connect-k",
      type=int,
      default=2,
      help="Fallback si no hay paths conectables: conecta nodos a sus K vecinos cercanos",
   )
   parser.add_argument(
      "--output",
      default="ruta.svg",
      help="Ruta de salida para SVG con ruta",
   )
   parser.add_argument(
      "--list-nodes",
      action="store_true",
      help="Mostrar nodos disponibles y salir",
   )
   args = parser.parse_args()

   try:
      base_nodes, raw_edges, tree = parse_svg(args.svg_file)
      nodes = base_nodes
      if not raw_edges:
         nodes, raw_edges = build_path_network(
            tree,
            base_nodes,
            attach_max_distance=args.path_attach_distance,
         )
         if raw_edges:
            print(
               "Aviso: no se encontraron lineas <line data-from='...' data-to='...'>. "
               f"Se generaron {len(raw_edges)} conexiones usando red de elementos <path>."
            )
         else:
            raw_edges = generate_edges_from_proximity(base_nodes, k_neighbors=args.auto_connect_k)
            nodes = base_nodes
            print(
               "Aviso: no se pudieron inferir conexiones desde <path>. "
               f"Se usa fallback por proximidad con {len(raw_edges)} conexiones (k={args.auto_connect_k})."
            )
      graph, weighted_edges = build_graph(nodes, raw_edges)
   except ValueError as exc:
      print(f"Error: {exc}")
      return

   if args.list_nodes:
      _print_available_nodes(nodes)
      return

   if not weighted_edges:
      print("Error: no fue posible construir conexiones entre nodos.")
      return

   _print_available_nodes(nodes)
   try:
      start = _resolve_node_input(args.start, nodes) if args.start else _choose_node("Nodo origen: ", nodes)
      goal = _resolve_node_input(args.goal, nodes) if args.goal else _choose_node("Nodo destino: ", nodes)
   except ValueError as exc:
      print(f"Error: {exc}")
      return

   try:
      path, total_cost = a_star(graph, nodes, start, goal)
   except ValueError as exc:
      print(f"Error: {exc}")
      return

   print("Ruta encontrada:")
   visible_path = [node_id for node_id in path if not node_id.startswith(JUNCTION_PREFIX)]
   if visible_path:
      print(" -> ".join(visible_path))
   else:
      print(" -> ".join(path))
   print(f"Costo total: {total_cost:.2f}")

   output_file = args.output
   try:
      draw_path_on_svg(tree, path, nodes, output_file)
      print(f"SVG con ruta guardado en: {output_file}")

      png_output = f"{os.path.splitext(output_file)[0]}.png"
      export_svg_to_png(output_file, png_output)
      print(f"PNG generado automaticamente en: {png_output}")
   except ValueError as exc:
      print(f"No se pudo exportar la ruta: {exc}")


if __name__ == "__main__":
   main()
    
